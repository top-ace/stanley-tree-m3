module
public import StanleyM3.Pairing.Directions
public import StanleyM3.Connected.JetBranch

/-! Free marks through position L. Only the last position can carry
a positive cost e. Below that position the convolution has a common
kernel, so the slopes agree below k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv)
variable {e : ℕ}

def price (a L e i : ℕ) :=
  if i = a-L then e else if a-L < i ∧ i ≤ a then 0 else i

theorem price_low (hb : 2*L < a) (e : ℕ) (i : ℕ) (hi : i ≤ L) :
    price a L e i = i := by simp [price,show i ≠ a-L by omega,show ¬a-L < i by omega]

theorem price_mark (hb : 2*L < a) (e : ℕ) (hi : i < L) :
    price a L e (a-i) = 0 := by
  simp [price,show a-i ≠ a-L by omega,show a-L < a-i by omega]

theorem price_last (a L e : ℕ) : price a L e (a-L) = e := by simp [price]

theorem price_changed (hi : price a L e i ≠ i) :
    a-L ≤ i ∧ i ≤ a := by
  unfold price at hi
  split_ifs at hi <;> omega

theorem common_agree (g : Gamma a m s k l h u) (hu : CommonUpper (l+h) L)
    (hb : 2*L < a) (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j ≤ L) :
    Agree k (slope (a-j) y) (slope (a-j) x) := by
  have hxo := g.maximal x hx
  have hyo := g.maximal y hy
  have hp := hu.same hy hx (hyo.trans hxo.symm)
  rw [slope,slope,← E_eq hyo,← E_eq hxo,convolution _ (by omega),convolution _ (by omega)]
  apply agree_sum
  intro i hi
  rw [hp.K_eq (show j-i ≤ L by omega) (by omega)]
  apply (Agree.refl k _).mul
  by_cases hik : i < k
  · rw [show layer y.P i = layer x.P i from g.failure.prefix i hik y hy x hx]
    exact Agree.refl _ _
  exact fun t ht => (upper_low y (show t < i by omega)).trans (upper_low x (by omega)).symm

structure Stage (a m s k L e : ℕ) (l h u : Multiset RTree) : Prop extends Gamma a m s k l h u where
  cover : k ≤ L
  half : 2*L < a
  charge : e ≤ k
  known : CommonUpper (l+h) (L-1)
  last : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree (k-e) (slope (a-L) y) (slope (a-L) x)

theorem Gamma.stage (g : Gamma a m s k l h u) (hc : k ≤ L) (hb : 2*L < a)
    (hu : CommonUpper (l+h) L) : Stage a m s k L 0 l h u :=
  ⟨g,hc,hb,Nat.zero_le _,fun j hj => hu j (by omega),
    fun _ hx _ hy => common_agree g hu hb hx hy le_rfl⟩

theorem tail_no_top (ho : x.order = a) : pderiv a (tailQ x) = 0 := by
  rw [tailQ,map_sub,top_deriv ho,p,ho,MvPolynomial.pderiv_X_self,sub_self]

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem price_le (i : ℕ) : price a L e i ≤ i := by
  have := w.cover
  have := w.half
  have := w.charge
  unfold price
  split_ifs <;> omega

theorem price_a : price a L e a = 0 := by
  simpa using price_mark w.half e (w.positive.trans_le w.cover)

theorem cross (hx : x ∈ l) (hy : y ∈ h) :
    CostLow (price a L e) k (tailQ y-tailQ x) := by
  have ho := w.left x hx
  have ho' := w.right y hy
  have hk := w.short
  have hb := w.half
  have hl : Agree k (tailQ y) (tailQ x) :=
    ((tail_prefix ho').mono (by omega)).trans
      ((w.failure.prefix.cross hx hy).symm.trans ((tail_prefix ho).symm.mono (by omega)))
  apply CostLow.of_high (a := a) (agree_sub.mpr hl) _ (price_low hb e)
  · intro i hi
    have hv := price_changed hi
    refine ⟨by omega,?_⟩
    by_cases hia : i = a
    · subst i
      rw [map_sub,tail_no_top ho',tail_no_top ho,sub_zero]
      exact Agree.refl _ _
    rw [map_sub,slope_tail ho' (by omega),slope_tail ho (by omega),agree_sub]
    have hx' := Multiset.mem_add.mpr (Or.inl hx : x ∈ l ∨ x ∈ h)
    have hy' := Multiset.mem_add.mpr (Or.inr hy : y ∈ l ∨ y ∈ h)
    by_cases he : i = a-L
    · subst i; rw [price_last]; exact w.last _ hx' _ hy'
    have hs := common_agree w.toGamma w.known (by omega) hx' hy'
      (show a-i ≤ L-1 by omega)
    rw [Nat.sub_sub_self hv.2] at hs
    exact hs.mono (Nat.sub_le _ _)
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le ((Connected.tail_degree y).trans_eq ho')
    ((Connected.tail_degree x).trans_eq ho))

theorem precision : CostLow (price a L e) (m*k) (forest l-forest h) :=
  w.cost_dvd _ w.price_a (fun _ hx _ hy => w.cross hx hy)

end Stage
end StanleyM3.Pairing

