module
public import StanleyM3.FiveDetails.Separation

/-! At the endpoint the highest mark degree has only the pure z term. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}
variable (v₀ : Variation g x y q w q q)
include v₀

theorem Variation.end_pencil (i : Fin m) :
    pencil (slopeAt a k x) (jump a q x y) = C (eps k q q a x y i) := by
  have hs : q<q+k := by have := g.positive;omega
  have he : pencil (slopeAt a k x) (jump a q x y) =
      C ((pencil (slopeAt a k x) (jump a q x y)).coeff 0) := by
    ext d : 2
    by_cases hi : d=0
    · rw [hi,coeff_C_zero]
    rw [coeff_C,ite_eq_right hi,v₀.short_vanish hs (by omega)]
  have hc := congrArg (eval (-slopeAt a k x i)) he
  rw [v₀.pencil_at,eval_C] at hc
  have hp : Pure q (jump a q x y i) := by rw [v₀.end_jump hs.le];exact layer_pure ..
  rw [he,← hc,eps,Cross.layer_self hp]

theorem Variation.end_pure (b z : Fin m) :
    Pure (w+k) (den k x b z*eps k q q a x y b) := by
  have he := Pairing.pure_mul (v₀.den_pure b z) (v₀.eps_pure q b)
  rwa [v₀.order,Nat.add_comm k] at he

theorem Variation.end_fixed (b z : Fin m) :
    pderiv a (den k x b z*eps k q q a x y b)=0 ∧
    pderiv (a-k) (den k x b z*eps k q q a x y b)=0 := by
  have hp := v₀.eps_pure q b
  have hh := v₀.top
  rw [v₀.order] at hp
  exact ⟨Cross.pure_fixed (v₀.end_pure b z) hh,by
    rw [pderiv_mul,(v₀.den_fixed b z).2,Cross.pure_fixed hp (by omega : w<a-k),zero_mul,
      mul_zero,add_zero]⟩

theorem Variation.end_top (b z : Fin m) (ht : r+t=m-1) :
    mix a (a-k) r t (adj a k q x y b z (core l h)) =
      mix a (a-k) r t (cell a k 0 (m-1) (den k x b z*eps k q q a x y b)) := by
  have hk := g.positive
  have hs := g.short
  rw [v₀.adj_highest b z ht,v₀.raw_highest ht,v₀.end_pencil b,coeff_C,
    cell_mix (v₀.end_fixed b z).1 (v₀.end_fixed b z).2 (by omega)]
  by_cases hr : r=0
  · subst r
    rw [show t=m-1 by omega,ite_eq_left rfl,pd_zero,Cross.pd_pow]
    simp only [Nat.factorial_zero,one_mul,pow_zero,mul_one,nsmul_eq_mul]
    ring
  rw [ite_eq_right hr,smul_zero,mul_zero,pd_past _ _ _ (Nat.pos_of_ne_zero hr),
    mul_zero,zero_mul]

theorem Variation.end_mark (b z : Fin m) :
    Cross.MarkBound a (a-k) (m-1) (adj a k q x y b z (core l h) -
      cell a k 0 (m-1) (den k x b z*eps k q q a x y b)) := by
  intro r t ht
  rw [mix_sub,v₀.end_top b z ht,sub_self]

end StanleyM3.FiveDetails
