module
public import StanleyM3.Cross.Start

/-! Returning a positive cost to the second mark, on an affine row. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

open HFT (cut cut_p)

def price (a k e i : ℕ) := if i=a then 0 else if i=a-k then e else i

theorem price_top (a k e : ℕ) : price a k e a = 0 := by simp [price]

theorem price_last (ha : 0 < a) (hk : 0 < k) (e : ℕ) : price a k e (a-k) = e := by
  simp [price,show a-k ≠ a by omega]

theorem price_le (he : e ≤ a-k) (i : ℕ) : price a k e i ≤ i := by
  unfold price
  split_ifs <;> omega

theorem cut_tail (hx : x.order = a) : cut a (tailQ x) = tailQ x := by
  have hp := x.order_pos
  rw [tailQ,map_sub,Q_eq,map_add,HFT.cut_P x hx.le,U,
    HFT.cut_complete (HFT.cut_P x hx.le) hx.le,cut_p hp hx.le]

theorem rate_price (hf : cut a F = F) (k : ℕ) :
    cost (rate a k) F = cost (price a k 0) F := by
  have he : (cost (rate a k)).comp (cut a) = (cost (price a k 0)).comp (cut a) := by
    apply MvPolynomial.algHom_ext
    intro i
    change cost _ (cut a (p i)) = cost _ (cut a (p i))
    by_cases hi : 1 ≤ i ∧ i ≤ a
    · rw [cut_p hi.1 hi.2,cost_p,cost_p]
      simp only [rate,price,max_eq_right hi.1]
      split_ifs <;> simp_all
    rw [show cut a (p i) = 0 by simp [cut,p,hi],map_zero,map_zero]
  simpa only [AlgHom.comp_apply,hf] using DFunLike.congr_fun he F

theorem cost_same {d d' : ℕ → ℕ} (hh : ∀ i, d i ≠ d' i → pderiv i F = 0) :
    cost d F = cost d' F := by
  rw [cost,cost,MvPolynomial.aeval_eq_eval₂Hom,MvPolynomial.aeval_eq_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro i hi _
  rw [show d i = d' i by by_contra hn; exact avoids (hh i hn) hi]

theorem price_inactive (ht : pderiv a F = 0) (hz : pderiv (a-k) F = 0) (e : ℕ) :
    cost (price a k e) F = wt F := by
  change cost _ F = cost id F
  apply cost_same
  intro i hi
  by_cases hx : i=a
  · rwa [hx]
  by_cases hy : i=a-k
  · rwa [hy]
  exact (hi (by simp [price,hx,hy])).elim

def body (a k : ℕ) (x : RTree) : R := tailQ x - p (a-k)*slope (a-k) x

theorem independent (hx : x.order = a) (hp : 0 < k) (hk : 2*k < a) :
    pderiv a (body a k x) = 0 ∧ pderiv (a-k) (body a k x) = 0 := by
  have ho : a-k < a := by omega
  have hb : (wt (slope (a-k) x)).natDegree ≤ k := (slope_bound hx _).trans (by omega)
  constructor
  · rw [body,map_sub,pderiv_mul,p,pderiv_X_of_ne ho.ne,
      Connected.pderiv_of_degree (hb.trans_lt (show k < a by omega)),
      zero_mul,mul_zero,zero_add,sub_zero,tailQ,map_sub,hx,top_deriv hx,p,pderiv_X_self,sub_self]
  rw [body,map_sub,pderiv_mul,p,pderiv_X_self,slope_const hx (by omega),
    mul_zero,one_mul,add_zero,slope_tail hx ho,sub_self]

theorem line_price (hx : x.order = a) (hp : 0 < k) (hk : 2*k < a) (e : ℕ) :
    cost (price a k e) (tailQ x) =
      wt (body a k x) + C (p (a-k))*X^e*wt (slope (a-k) x) := by
  obtain ⟨h₁,h₂⟩ := independent hx hp hk
  have hb : (wt (slope (a-k) x)).natDegree ≤ k := (slope_bound hx _).trans (by omega)
  have hs := Pairing.cost_fixed (c := price a k e) (fun i (hi : i ≤ k) => by
    simp [price,show i ≠ a by omega,show i ≠ a-k by omega]) hb
  rw [← price_inactive h₁ h₂ e,← hs,body,map_sub,map_mul,cost_p,
    price_last (by omega) hp,sub_add_cancel]

theorem line_eq (hx : x.order = a) (hp : 0 < k) (hk : 2*k < a) :
    line a k x = wt (body a k x) + C (p (a-k))*wt (slope (a-k) x) := by
  rw [line,scaled,rate_price (cut_tail hx),line_price hx hp hk,pow_zero,mul_one]

end StanleyM3.Cross
