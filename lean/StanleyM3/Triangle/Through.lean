module
public import StanleyM3.Triangle.Rows

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}
variable {B A : RTree → Series} {F G U : RTree → ℚ[X]}

def Through (T : Multiset RTree) (r n : ℕ) (A : RTree → Series) : Prop :=
  ∀ i < n, Generated T r n (fun x => (A x).coeff i)

theorem Through.base (T : Multiset RTree) (r n : ℕ) : Through T r n (deriv r) :=
  fun _ hi => .basis hi

theorem Through.common (h : ∀ x∈T, ∀ y∈T, Close n (A x) (A y)) : Through T r n A :=
  fun _ hi => .common fun x hx y hy => (h x hx y hy).coeff hi

theorem Through.change (h : Through T r n A) (he : ∀ x∈T,Close n (B x) (A x)) :
    Through T r n B :=
  fun _ hi => (h _ hi).eq fun _ hx => (he _ hx).coeff hi

theorem Through.add (h : Through T r n A) (h' : Through T r n B) :
    Through T r n (fun x => A x + B x) :=
  fun _ hi => ((h _ hi).add (h' _ hi)).eq fun _ _ => coeff_add ..

theorem Through.fixed (h : Through T r n A) (Z : Series) :
    Through T r n (fun x => Z*(A x)) := by
  intro i hi
  simp only [coeff_mul]
  apply Generated.sum
  rintro ⟨u,v⟩ hv
  simp only [mem_antidiagonal] at hv
  exact (h v (by omega)).scale _

theorem Through.times (h : Through T r n A)
    (hb : ∀ z∈T,Close n (B z) (B x)) : Through T r n (fun z => B z*A z) :=
  (h.fixed (B x)).change fun _ hz => (hb _ hz).mul_right _

theorem Through.cancel {Z : Series} (h : Through T r n (fun x => Z*A x))
    (hz : Z.coeff 0=1) : Through T r n A := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let S := (antidiagonal i).erase (0,i)
    have hh : Generated T r n
        (fun x => ∑ p∈S,Z.coeff p.1*(A x).coeff p.2) := by
      apply Generated.sum
      rintro ⟨j,k⟩ hj
      simp only [S,mem_erase,ne_eq,Prod.mk.injEq,mem_antidiagonal] at hj
      exact (ih k (by omega) (by omega)).scale _
    apply ((h i hi).sub hh).eq
    intro x _
    rw [coeff_mul,← add_sum_erase _ _ (show (0,i) ∈ antidiagonal i by simp),hz,one_mul]
    exact (add_sub_cancel_right ..).symm

theorem Through.layer {U : RTree → R} (h : Through T r n (fun x => geom (U x))) (j : ℕ) :
    Through T r n (fun x => geom (StanleyM3.layer (U x) j)) := by
  intro i hi
  simp only [geom_layer,coeff_C_mul_X_pow]
  by_cases he : i=j
  · subst j;simp only [ite_true];exact h i hi
  simp only [ite_eq_right he]
  exact .common (fun _ _ _ _ => rfl)


theorem Through.complete {U : RTree → R} (h : Through T r n (fun x => geom (U x))) (j : ℕ) :
    Through T r n (fun x => geom (StanleyM3.complete j (U x))) := by
  intro i hi
  simp only [geo_complete,coeff_C_mul_X_pow]
  by_cases he : i=j
  · subst j
    simp only [ite_true]
    apply Generated.scale
    exact Generated.sum _ (fun j hj => h j ((mem_range.mp hj).trans hi))
  simp only [ite_eq_right he]
  exact .common (fun _ _ _ _ => rfl)

theorem Through.congr (h : Through T r n A) (he : ∀ x∈T, B x=A x) :
    Through T r n B := h.change (fun x hx => by rw [he _ hx];exact Close.refl ..)

end StanleyM3.Triangle
