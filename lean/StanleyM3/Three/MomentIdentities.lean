module
public import StanleyM3.Three.PowerRows

/-! Ordered partial derivatives of the square sum. The repeated-mark
cases have the same formula as the distinct-mark cases. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open MvPolynomial (pderiv pderiv_mul)

def sqSum (l h : Multiset RTree) := bracket l h fun x => x.Q ^ 2
def sourceQ (x : RTree) := geom x.Q

theorem pd_bracket (l h : Multiset RTree) (f : RTree → R) (i : ℕ) :
    pderiv i (bracket l h f) = bracket l h (fun x => pderiv i (f x)) := by
  simp only [bracket,map_sub,map_multiset_sum,Multiset.map_map,Function.comp_def]

theorem first_pd (l h : Multiset RTree) (i : ℕ) :
    geom (pderiv i (bracket l h Q)) = bracket l h (deriv i) := by
  rw [pd_bracket,bracket_map];rfl

theorem square_zero (l h : Multiset RTree) :
    geom (sqSum l h) = bracket l h (fun x => sourceQ x * sourceQ x) := by
  rw [sqSum,bracket_map]
  exact bracket_eq fun _ _ => by rw [sq,map_mul];rfl

theorem square_single (l h : Multiset RTree) (i : ℕ) :
    geom (pderiv i (sqSum l h)) = 2*bracket l h (fun x => deriv i x * sourceQ x) := by
  rw [sqSum,pd_bracket,bracket_map,← bracket_mul]
  exact bracket_eq fun _ _ => by rw [sq,pderiv_mul,map_add,map_mul,map_mul,deriv,sourceQ];ring

theorem square_double (l h : Multiset RTree) (i j : ℕ) :
    geom (pderiv j (pderiv i (sqSum l h))) =
      2*(bracket l h (fun x => deriv i x * deriv j x) +
        bracket l h (fun x => Disjoint.mix i j x * sourceQ x)) := by
  rw [sqSum,pd_bracket,pd_bracket,bracket_map,← Disjoint.bracket_add,← bracket_mul]
  apply bracket_eq
  intro x _
  simp only [sq,pderiv_mul,map_add,map_mul,deriv,sourceQ,Disjoint.mix]
  ring

theorem triple_single (q : Alpha a 3 s c k l h u v)
    (ht : a < 3*r) (hr : 0 < r) :
    geom (pd r 3 (sqSum l h)) = 6 * bracket l h (fun x => Disjoint.mix r r x * deriv r x) := by
  change geom (pderiv r (pderiv r (pderiv r _))) = _
  rw [sqSum,pd_bracket,pd_bracket,pd_bracket,bracket_map,← bracket_mul]
  apply bracket_eq
  intro x hx
  have hh := cubic_zero (q.maximal _ hx) (i := r) (j := r) (by omega) hr
  simp only [sq,pderiv_mul,map_add,map_mul,hh,map_zero,deriv,Disjoint.mix]
  ring

theorem triple_mixed (q : Alpha a 3 s c k l h u v)
    (hi : i+z > a) (hj : j+z > a) (hz : z ≤ a) :
    geom (pderiv j (pderiv i (pderiv z (sqSum l h)))) =
      2*bracket l h (fun x => Disjoint.mix i j x * deriv z x) := by
  rw [sqSum,pd_bracket,pd_bracket,pd_bracket,bracket_map,← bracket_mul]
  apply bracket_eq
  intro x hx
  have hi' := quadratic_zero (q.maximal _ hx) (j := i) (by omega) hz
  have hj' := quadratic_zero (q.maximal _ hx) (j := j) (by omega) hz
  simp only [sq,pderiv_mul,map_add,map_mul,hi',hj',map_zero,deriv,Disjoint.mix]
  ring

end StanleyM3.Three

