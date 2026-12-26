module
public import StanleyM3.Cross.Chain

/-! Removing lower order chain-rule terms at the genuine root. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


open Pairing (CostLow)

theorem take_main {D : ℕ → ℕ} (hh : At (cost D (F+G)) n A) (he : CostLow D (n+1) G) :
    At (cost D F) n A := by
  have h₁ := hh.dvd
  rw [map_add] at h₁
  refine ⟨(dvd_add_left (he.mono (Nat.le_succ _))).mp h₁,?_⟩
  have h₂ := hh.coeff
  rwa [map_add,coeff_add,X_pow_dvd_iff.mp he _ (Nat.lt_succ_self _),add_zero] at h₂

theorem first_main {D : ℕ → ℕ} (hd : D a=0) (hr : r ≠ a)
    (hf : CostLow D (n+1) F) (hh : At (cost D (pderiv r (subst a B F))) n A) :
    At (cost D (subst a B (pderiv r F))) n A := by
  rw [subst_rule hr] at hh
  exact take_main hh ((subst_low_cost hd (zero_cost_pd hd hf 1) B).left _)

theorem second_main {D : ℕ → ℕ} (hd : D a=0) (hr : r ≠ a)
    (hf : CostLow D (n+1) F) (hf' : CostLow D (n+1) (pderiv r F))
    (hh : At (cost D (pderiv r (pderiv r (subst a B F)))) n A) :
    At (cost D (subst a B (pderiv r (pderiv r F)))) n A := by
  rw [subst_rule hr,map_add,pderiv_mul,subst_rule hr B (pderiv a F),
    MvPolynomial.pderiv_comm r a F] at hh
  have h₁ : CostLow D (n+1) (pderiv a F) := zero_cost_pd hd hf 1
  exact first_main hd hr hf' (take_main hh
    (((subst_low_cost hd h₁ B).left _).add (((subst_low_cost hd (zero_cost_pd hd hf' 1) B).add
      ((subst_low_cost hd (zero_cost_pd hd h₁ 1) B).left _)).left _)))

include q

theorem Edge.fee1 : CostLow (freePrice a k) (w-g) (pderiv (a-j) (core l h)) :=
  q.move.cost q.toOpening

theorem Edge.band2 :
    Band ((m-1)*a+s-2*(a-j)) a (pderiv (a-j) (pderiv (a-j) (core l h))) := by
  have hm := q.three
  have ht := Nat.mul_le_mul_right a (show 2 ≤ m-1 by omega)
  have he : m*a=(m-1)*a+a := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have hv := q.core_low.pd (a-j)
  rw [map_zero] at hv
  have hv' := hv.pd (a-j)
  rw [map_zero] at hv'
  exact ⟨hv'.mono (by omega), (pd_bound (pd_bound (core_high q.toPair) (a-j)) (a-j)).trans
    (by omega)⟩

theorem Edge.costs (ht : t ≠ b) :
    ∃ A B, At (series a k (subst a (-tailQ (x b)) (pderiv (a-j) (core l h)))) (w-g) A ∧
      At (series a k (subst a (-tailQ (x b)) (pderiv (a-j) (pderiv (a-j) (core l h)))))
        (w-(g+g)) B ∧
      (p (a-k)*fixedR a k H x b t)*A =
        (m-1:ℕ) * fixedS a j H g x b t * part (freePrice a k) w
          (subst a (-tailQ (x b)) (core l h)) ∧
      (p (a-k)*fixedR a k H x b t)^2*B =
        (m-1:ℕ) * (((m-1:ℕ):R)-1) * fixedS a j H g x b t ^2 * part (freePrice a k) w
          (subst a (-tailQ (x b)) (core l h)) := by
  obtain ⟨U,A,B,hU,hA,hB,h₁,h₂⟩ := q.response ht
  have hp : a-j≠a := by have := q.half_j;have := q.later;omega
  have hw := q.twog
  have hg := q.advance
  refine ⟨A,B,first_main (price_a ..) hp (q.free_cost.mono (by omega))
    (unshift_at hA (by omega)),second_main (price_a ..) hp (q.free_cost.mono (by omega))
    (q.fee1.mono (by omega)) (unshift_at hB hw),?_,?_⟩
  · exact h₁.trans (congrArg _ hU.coeff.symm)
  exact h₂.trans (congrArg _ hU.coeff.symm)

end StanleyM3.Cross
