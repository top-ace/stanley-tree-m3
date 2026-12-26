module
public import StanleyM3.HighCol.LowGeometry

/-! Agreement in ordinary degree after partial geometric specialization.
Completion raises this degree by one, and multiplication by a normalized
factor preserves the first difference. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree
open MvPolynomial (pderiv)
variable {d i j r n a h : ℕ} {F G H J : R} {x y : RTree}

def Near (d n : ℕ) (F G : R) := ∀ i < n, part d i F = part d i G

theorem Near.mono (h : Near d n F G) (hi : i ≤ n) : Near d i F G :=
  fun _ hj => h _ (hj.trans_le hi)

theorem near_succ : Near d (n+1) F G ↔ Near d n F G ∧ part d n (F-G) = 0 := by
  rw [part_sub, sub_eq_zero]
  refine ⟨fun h => ⟨h.mono (Nat.le_succ n), h n (Nat.lt_succ_self _)⟩, ?_⟩
  rintro ⟨h, h'⟩ i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
  · exact h'
  exact h i hlt

theorem Near.add (h : Near d n F G) (h' : Near d n H J) : Near d n (F+H) (G+J) :=
  fun i hi => by rw [part_add, part_add, h i hi, h' i hi]

theorem Near.mul (h : Near d n F G) (h' : Near d n H J) : Near d n (F*H) (G*J) := by
  intro i hi
  rw [part, part, map_mul, map_mul, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := Finset.mem_antidiagonal.mp hb
  exact congrArg₂ (· * ·) (h b.1 (by omega)) (h' b.2 (by omega))

theorem Near.mul_first (h : Near d n F G) (H : R) :
    part d n ((F-G)*H) = part d n (F-G) * part d 0 H := by
  rw [part, map_mul, coeff_mul, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · rfl
  rintro ⟨i, j⟩ hb hne
  simp only [Finset.mem_antidiagonal, ne_eq, Prod.mk.injEq] at hb hne
  change part d i (F-G) * part d j H = _
  rw [part_sub, h i (by omega), sub_self, zero_mul]

theorem Near.product_first (h : Near d n F H) (h' : Near d n G J) :
    part d n (F*G-H*J) =
      part d n (F-H) * part d 0 G + part d 0 H * part d n (G-J) := by
  rw [show F*G-H*J = (F-H)*G + (G-J)*H by ring, part_add,
    h.mul_first, h'.mul_first, mul_comm _ (part d 0 H)]

theorem Near.cancel (h : Near d n F H) (h' : Near d n (F*G) (H*J))
    (hu : part d 0 H = 1) : Near d n G J := by
  induction n with
  | zero => exact fun _ hi => by omega
  | succ n ih =>
    obtain ⟨hf, he⟩ := near_succ.mp h
    obtain ⟨hp, hq⟩ := near_succ.mp h'
    have hg := ih hf hp
    rw [hf.product_first hg, he, zero_mul, zero_add, hu, one_mul] at hq
    exact near_succ.mpr ⟨hg, hq⟩

theorem Near.deriv (hd : 0 < d) (hr : d ≤ r) (h : Near d (n+1) F G) :
    Near d n (pderiv r F) (pderiv r G) := by
  intro i hi
  rw [← deriv_part hd hr, ← deriv_part hd hr, h (i+1) (by omega)]

theorem Near.complete (h : Near d n F G) (k : ℕ) :
    Near d (n+1) (StanleyM3.complete k F) (StanleyM3.complete k G) := by
  intro i hi
  cases i with
  | zero => simp [part_zero, StanleyM3.complete, p]
  | succ i =>
    rw [part, part, StanleyM3.complete, StanleyM3.complete, map_sum, map_sum, finsetSum_coeff,
      finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    change part d (i+1) (_ * _) = part d (i+1) (_ * _)
    rw [mul_comm, mul_comm (p _), part_mul_p, part_mul_p, ← layer_part, ← layer_part, h i (by omega)]

theorem Near.leading_Q (ho : x.order = y.order) (h : Near d n x.P y.P) :
    part d n (x.Q-y.Q) = part d n (x.P-y.P) := by
  rw [Q_eq, Q_eq, part_sub, part_add, part_add, U, U, ho, (h.complete y.order) n (by omega),
    part_sub, add_sub_add_right_eq_sub]

theorem Near.toQ (ho : x.order = y.order) (h : Near d n x.P y.P) : Near d n x.Q y.Q := by
  rw [Q_eq, Q_eq, U, U, ho]
  exact h.add ((h.complete _).mono (Nat.le_succ _))

theorem Near.toP (ho : x.order = y.order) (h : Near d n x.Q y.Q) : Near d n x.P y.P := by
  induction n with
  | zero => exact fun _ hi => by omega
  | succ n ih =>
    obtain ⟨hh, he⟩ := near_succ.mp h
    have hp := ih hh
    exact near_succ.mpr ⟨hp, (hp.leading_Q ho).symm.trans he⟩

theorem part_P_zero (d : ℕ) (x : RTree) : part d 0 x.P = 1 := by
  rw [part_zero, Centroid.constant_P, map_one]

theorem part_Q_zero (d : ℕ) (x : RTree) : part d 0 x.Q = 1 := by
  rw [part_zero, Centroid.constant_Q, map_one]

theorem near_P_one (d : ℕ) (x y : RTree) : Near d 1 x.P y.P := by
  intro i hi
  rw [show i = 0 by omega, part_P_zero, part_P_zero]

theorem eval_tail_iff (ho : x.order = y.order) :
    cost d (M3.tailQ x) = cost d (M3.tailQ y) ↔ x = y := by
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  rw [M3.tailQ, M3.tailQ, ho, map_sub, map_sub, sub_left_inj] at h
  apply cost_P_injective d ho
  ext i : 2
  have hn : Near d (i+1) x.Q y.Q := fun j _ => by rw [part, part, h]
  exact hn.toP ho i (by omega)

theorem tail_diff (ho : x.order = y.order) (d : ℕ) :
    cost d (M3.tailQ x) - cost d (M3.tailQ y) = cost d (x.Q-y.Q) := by
  rw [M3.tailQ, M3.tailQ, ho, map_sub, map_sub, sub_sub_sub_cancel_right, map_sub]

end StanleyM3.HighCol
