module
public import StanleyM3.Connected.PositiveMark

/-! At scale zero every opposite slope has the same constant as the
chosen row. The derivative of the smaller forest counts the direct
branches of size r. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv)
variable {a m s r k i j : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {P Q : Bi} {f g : ℚ[X]}

def epsilon (r : ℕ) (x : RTree) : ℚ := MvPolynomial.constantCoeff (pderiv r (tailQ x))
def countR (r : ℕ) (u : Multiset RTree) := (u.map order).count r

theorem At.sub (hp : At P k f) (hq : At Q k g) : At (P-Q) k (f-g) :=
  ⟨dvd_sub hp.low hq.low,by rw [coeff_sub,hp.value,hq.value]⟩

theorem coeff_at_zero (P Q : Bi) : (P*Q).coeff 0 = P.coeff 0 * Q.coeff 0 :=
  coeff_first_left (by simp) Q

theorem epsilon_value (r : ℕ) (x : RTree) :
    (J r 0 1 (tailQ x)).coeff 0 = C (epsilon r x) := by
  rw [J_one,pow_zero,one_mul,xi_zero]; rfl

theorem forest_count (hs : ∀ y ∈ u, y.order ≤ r) :
    (J r 0 1 (forest u)).coeff 0 = C (countR r u : ℚ) := by
  have hn : r ∉ ((u.bind Centroid.descendants).map order) := by
    intro he
    obtain ⟨z,hz,hzo⟩ := Multiset.mem_map.mp he
    obtain ⟨y,hy,hzy⟩ := Multiset.mem_bind.mp hz
    exact (Centroid.descendant_lt hzy).not_ge ((hs y hy).trans_eq hzo.symm)
  rw [J_one,pow_zero,one_mul,xi_zero,Centroid.single_deriv,← P_node,
    Centroid.coeff_P,Centroid.descendants_node,Multiset.map_add,Multiset.count_add,
    Multiset.count_eq_zero.mpr hn,add_zero,countR]

theorem slope_power (r j : ℕ) (x : RTree) :
    (J r 0 1 ((-tailQ x)^j)).coeff 0 =
      C ((j:ℚ)*epsilon r x) * (-1)^j := by
  induction j with
  | zero => simp [J_one]
  | succ j ih =>
    rw [pow_succ,J_one_mul,coeff_add,coeff_at_zero,coeff_at_zero,ih,xi_root_zero,
      map_neg,coeff_neg,epsilon_value,map_pow,coeff_zero_eq_eval_zero (p := (xi (-tailQ x))^j),
      eval_pow,← coeff_zero_eq_eval_zero,xi_root_zero,Nat.cast_succ,map_mul,map_mul,map_add,
      map_one,pow_succ]
    ring

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem count_pos : 0 < countR r u := by
  obtain ⟨y,hy,hyo⟩ := w.occurs
  exact Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨y,hy,hyo⟩)

theorem eps_eq (hx : x ∈ l) (hy : y ∈ h) : epsilon r y = epsilon r x := by
  have h := X_pow_dvd_iff.mp (w.aligned_zero hx y hy) 0 (cross_positive w.pair hx hy)
  rw [crossVal,map_sub,coeff_sub,epsilon_value,epsilon_value,sub_eq_zero] at h
  exact C_injective h

theorem eps_sum (hx : x ∈ l) :
    (J r 0 1 (large a (m-1) h)).coeff 0 = C ((m:ℚ)*epsilon r x) := by
  rw [large_next w.pair,← w.pair.lenR]
  suffices ∀ t : Multiset RTree, (∀ z ∈ t, z ∈ h) →
      (J r 0 1 (t.map tailQ).sum).coeff 0 = C ((t.card:ℚ)*epsilon r x) from
    this h (fun _ hz => hz)
  intro t ht
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons z t ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,coeff_add,epsilon_value,
      w.eps_eq hx (ht z (by simp)),ih (fun y hy => ht y (Multiset.mem_cons_of_mem hy)),
      Multiset.card_cons,Nat.cast_succ,add_mul,one_mul,map_add,add_comm]

theorem root_first (hx : x ∈ l) :
    At (J r 0 1 (subst a (-tailQ x) (delta l h u v))) (rowOrder x h)
      (-(rowMark r 0 1 x h + rowProduct x h * C (countR r v : ℚ))) := by
  have ht := (jet_product w hx (w.aligned_zero hx) (b := h) (fun _ hz => hz)).1
  rw [delta_root w.pair hx,map_neg,J_one_mul]
  have h₁ := ht.dot.mul (At.zero (xi (forest v)))
  have h₂ := ht.base.mul (At.zero (J r 0 1 (forest v)))
  rw [xi_forest_zero,mul_one] at h₁
  rw [forest_count (show ∀ y ∈ v, y.order ≤ r from
    fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inr hy)))] at h₂
  exact (h₁.add h₂).neg

end Direct
end StanleyM3.Connected

