module
public import StanleyM3.Connected.SeriesOrder

/-! Boundary order and the first size exponent in that boundary layer.
These determine the order after substitution of a sufficiently large
formal branch root. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial
variable {z : Ser} {n v b : ℕ} {f : ℚ[X]} {F : ℚ[X][X]}

def XLow (f : ℚ[X]) (v : ℕ) : Prop := ∀ j < v, f.coeff j = 0
def ZLow (F : ℚ[X][X]) (v : ℕ) : Prop := ∀ i, XLow (F.coeff i) v

structure ZLead (F : ℚ[X][X]) (v b : ℕ) : Prop where
  low : ZLow F v
  before : ∀ i < b, (F.coeff i).coeff v = 0
  hit : (F.coeff b).coeff v ≠ 0

theorem ZLead.bound (h : ZLead F v b) : b ≤ F.natDegree := by
  apply le_natDegree_of_ne_zero
  exact fun e => h.hit (by rw [e,coeff_zero])

theorem exists_ZLead (h : F ≠ 0) : ∃ v b, ZLead F v b := by
  classical
  have he : ∃ v i : ℕ, (F.coeff i).coeff v ≠ 0 := by
    by_contra! he
    apply h
    ext i v
    rw [he,coeff_zero,coeff_zero]
  have hb := Nat.find_spec he
  refine ⟨Nat.find he,Nat.find hb,?_,?_,Nat.find_spec hb⟩
  · intro i j hj
    by_contra hn
    exact Nat.find_min he hj ⟨i,hn⟩
  · intro i hi
    by_contra hn
    exact Nat.find_min hb hi hn

theorem pull_constant (hz : z.constantCoeff = 0) (f : ℚ[X]) :
    (pull z f).constantCoeff = f.coeff 0 := by
  induction f using Polynomial.induction_on' with
  | add f g h k => rw [map_add (pull z),map_add,coeff_add,h,k]
  | monomial n c =>
    rw [show pull z (monomial n c) = PowerSeries.C c * z^n from eval₂_monomial _ _,
      map_mul,map_pow,PowerSeries.constantCoeff_C,hz,coeff_monomial_apply]
    cases n <;> simp

theorem pull_order_ge (hz : z.order = (n:ℕ∞)) (hf : XLow f v) :
    ((n*v : ℕ) : ℕ∞) ≤ (pull z f).order := by
  obtain ⟨g,hg⟩ := X_pow_dvd_iff.mpr hf
  rw [hg,map_mul,map_pow,pull_X,PowerSeries.order_mul,PowerSeries.order_pow,hz,
    nsmul_eq_mul,← Nat.cast_mul,Nat.mul_comm v n]
  exact le_self_add

theorem pull_order (hz : z.order = (n:ℕ∞)) (hn : 0 < n)
    (hf : XLow f v) (hc : f.coeff v ≠ 0) :
    (pull z f).order = ((n*v : ℕ) : ℕ∞) := by
  obtain ⟨g,hg⟩ := X_pow_dvd_iff.mpr hf
  have h0 : z.constantCoeff = 0 := by
    apply PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp
    rw [hz]
    exact_mod_cast hn
  have h : (pull z g).order = ((0:ℕ):ℕ∞) := by
    rw [PowerSeries.order_eq_nat,PowerSeries.coeff_zero_eq_constantCoeff_apply,pull_constant h0]
    rw [hg,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hc
    exact ⟨hc,by simp⟩
  rw [hg,map_mul,map_pow,pull_X,PowerSeries.order_mul,PowerSeries.order_pow,hz,h,
    Nat.cast_zero,add_zero,nsmul_eq_mul,← Nat.cast_mul,Nat.mul_comm v n]

theorem pull_term_ge (hz : z.order = (n:ℕ∞)) (hf : XLow f v) (i : ℕ) :
    ((n*v+i : ℕ) : ℕ∞) ≤ (pull z f * PowerSeries.X^i).order := by
  rw [PowerSeries.order_mul,PowerSeries.order_X_pow,Nat.cast_add]
  exact add_le_add (pull_order_ge hz hf) le_rfl

theorem sample_order_ge (hz : z.order = (n:ℕ∞)) (h : ZLow F v) :
    ((n*v : ℕ) : ℕ∞) ≤ (sample z F).order := by
  apply PowerSeries.nat_le_order
  intro k hk
  rw [sample,coe_eval₂RingHom,eval₂_eq_sum_range,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact PowerSeries.nat_le_order_iff.mp (pull_term_ge hz (h i) i) _ (by omega)

theorem sample_order (hz : z.order = (n:ℕ∞)) (h : ZLead F v b) (hb : b < n) :
    (sample z F).order = ((n*v+b : ℕ) : ℕ∞) := by
  let u := fun i => pull z (F.coeff i) * PowerSeries.X^i
  have hhit : (u b).order = ((n*v+b : ℕ) : ℕ∞) := by
    rw [show u b = _ from rfl,PowerSeries.order_mul,PowerSeries.order_X_pow,
      pull_order hz (by omega) (h.low b) h.hit,Nat.cast_add]
  apply order_congr hhit
  have he : sample z F = ∑ i ∈ Finset.range (F.natDegree+1), u i :=
    eval₂_eq_sum_range _ _
  rw [he,← Finset.add_sum_erase _ u (Finset.mem_range.mpr (Nat.lt_succ_of_le h.bound)),
    add_sub_cancel_left]
  apply PowerSeries.nat_le_order
  intro k hk
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hn := (Finset.mem_erase.mp hi).1
  rcases hn.lt_or_gt with hi|hi
  · have h0 : XLow (F.coeff i) (v+1) := by
      intro j hj
      rcases (show j ≤ v from by omega).eq_or_lt with e | e
      · rw [e]; exact h.before i hi
      exact h.low i j e
    apply PowerSeries.nat_le_order_iff.mp (pull_term_ge hz h0 i)
    rw [Nat.mul_succ]
    omega
  exact PowerSeries.nat_le_order_iff.mp (pull_term_ge hz (h.low i) i) _ (by omega)

end StanleyM3.Connected

