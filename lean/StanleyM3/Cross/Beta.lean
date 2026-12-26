module
public import StanleyM3.Cross.ThreeBack

/-! Cross-side alternative at the first failure. Only the exclusion of a mismatch with at least four rows is delegated. -/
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



theorem beta_mixed (q : Mixed a m s c k l h u v)
    (many : ∀ {w H J d e δ x y W P}, Mismatch a m s c k w H J d e δ l h u v x y W P →
      4 ≤ m → False) : False := by
  obtain ⟨x,y,h₀⟩ := q.align
  obtain ⟨w,H,g⟩ := opening q h₀
  rcases q.three.eq_or_lt with hm|hm
  · subst m
    exact threeback g
  obtain ⟨_,_,_,_,_,_,_,p⟩ := g.firstwrong
  exact many p hm

theorem beta (q : Comparison a m s c l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hv : ¬Common (l+h) (fun x => code x k))
    (many : ∀ {w H J d e δ x y W P}, Mismatch a m s c k w H J d e δ l h u v x y W P →
      4 ≤ m → False) : ∀ x ∈ l,∀ y ∈ h,code x k ≠ code y k :=
  fun x hx y hy he => beta_mixed ⟨q,hf,ht,hv,x,hx,y,hy,he⟩ many

theorem beta_three (q : Comparison a 3 s c l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hv : ¬Common (l+h) (fun x => code x k)) : ∀ x ∈ l,∀ y ∈ h,code x k ≠ code y k :=
  beta q hf ht hv fun _ hm => by omega

end StanleyM3.Cross
