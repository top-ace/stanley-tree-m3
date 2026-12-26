module
public import StanleyM3.Many.Strip

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}
variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem chart (hm : 4 ≤ m) : Chart a m s (a-J) (a-J-δ) l h v x y := by
  have hv : Pair a m s l h v v := q.cancel_small.symm ▸ q.toPair
  have hh := q.half_next hm
  have hd := q.distance
  have he := q.endpoint
  have hk := q.positive
  exact ⟨hv,⟨by omega,by omega,by omega⟩,q.paired.left,q.paired.right,
    fun i => (q.slope_pair i).symm⟩

theorem raw_low (τ : ℕ → ℚ) (i j : Fin m) :
    Van k (Arow τ x i-Arow τ y j) := by
  rw [Arow,Arow,← map_sub]
  exact readAt_low _ (agree_sub.mpr (q.rho_uniform i j))

theorem diag_low (τ : ℕ → ℚ) (i : Fin m) :
    Van (orders x y i) (Arow τ x i-Arow τ y i) := by
  rw [Arow,Arow,← map_sub]
  exact readAt_low _ (q.diagonal i).1

omit q in
theorem raw_unit (τ : ℕ → ℚ) (x : Fin m → RTree) (i : Fin m) :
    (Arow τ x i).coeff 0=1 := by
  rw [Arow,readAt_coeff,(bounds _).2,map_one]

theorem arrival_order (ht : t ∈ l+h) : (underneath J δ t).order=δ :=
  (q.arrives _ ht).upper_order q.distance

theorem tip_order (τ : ℕ → ℚ) (i : Fin m) :
    (readAt τ ((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)).natDegree ≤ δ := by
  apply (readAt_deg ..).trans
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((bounds _).1.trans_eq (arrival_order q (q.left_mem i)))
    ((bounds _).1.trans_eq (arrival_order q (q.right_mem i))))

omit q in
theorem common_trunk (τ : ℕ → ℚ) (i : Fin m) :
    (readAt τ (product (x i) J)).coeff 0=1 := by
  rw [readAt_coeff,product]
  rw [off_zero,map_one]

theorem arrival (τ : ℕ → ℚ) (i : Fin m) :
    Van (d+δ) ((Erow τ (a-J-δ) x i-Erow τ (a-J-δ) y i)-
      readAt τ (product (x i) J)*readAt τ ((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)) := by
  rw [Erow,Erow,← map_sub,← map_mul,← map_sub]
  exact readAt_low _ (agree_sub.mpr (q.reaches.unpaired_low i q.prior q.arrives))

theorem common_next (τ : ℕ → ℚ) (i j : Fin m) :
    X ∣ Erow τ (a-J-δ) x i-Erow τ (a-J-δ) y j := by
  have := q.beyond
  have := q.distance
  rw [X_dvd_iff,Erow,Erow,coeff_sub,readAt_coeff,readAt_coeff,
    M3.slope_zero (q.left_order _) (by omega) (by omega),
    M3.slope_zero (q.right_order _) (by omega) (by omega),
    show number (x i) (a-J-δ)=number (y j) (a-J-δ) from
      q.table _ (by omega) (by omega) _ (q.left_mem _) _ (q.right_mem _),sub_self]

theorem raw_contact : ∃ i j, i≠j ∧ heights k x i j-(H-e) = e := by
  obtain ⟨i,j,hn,he⟩ := q.achieved
  have := q.reduced
  exact ⟨i,j,hn,by rw [heights,← he];omega⟩

theorem delayed_diag (hJ : k<J) (i : Fin m) : m*k+(m-1)+1 ≤ orders x y i := by
  rcases q.history with hh|hh
  · omega
  have h₁ := q.room_J
  have h₂ := q.weights i
  have he (j) (hj : j ∈ univ.erase i) : heights k x i j + 1 + k ≤ J+(H-e) := by
    have := q.contact_lt_d (mem_erase.mp hj).1.symm
    omega
  have hl := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,sum_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_one] at hl
  have hm := q.three
  have h₃ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  unfold Cross.rowSum at h₂
  unfold heights at hl
  unfold orders
  omega

end StanleyM3.Many
