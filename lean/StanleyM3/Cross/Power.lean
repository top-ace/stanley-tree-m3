module
public import StanleyM3.Cross.Window

/-! A weighted congruence on the original product gives all lower moments,
even after translation by an arbitrary common baseline. This also applies
before cancellation of the smaller forests. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

open Pairing (CostLow)
open Moments (rootsPoly)
variable {n L d r j : ℕ} {D : ℕ → ℕ}

def reduced (D : ℕ → ℕ) (n : ℕ) : R →+* Jet n :=
  (Ideal.Quotient.mk (truncation n)).comp (cost D).toRingHom

theorem reduced_eq : reduced D n F = 0 ↔ CostLow D n F := by
  change Ideal.Quotient.mk (truncation n) (cost D F) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rfl

theorem mark_zero (hd : D a = 0) (hh : CostLow D n F) :
    (mark a F).map (reduced D n) = 0 := by
  ext i
  rw [coeff_map,coeff_zero]
  exact reduced_eq.mpr ((cost_fit hd _).mp hh i)

theorem mark_forest {S : Type} [CommRing S] (π : R →+* S)
    (ho : ∀ z ∈ l, z.order = a) (hx : univ.val.map x = l) (B : R) :
    ((mark a (forest l)).map π).comp (X + C (π (p a-B))) =
      rootsPoly (fun i => π (B-(x i).Q)) := by
  have h : mark a (forest l) = ∏ i, (X + C (tailQ (x i))) := by
    rw [forest,map_multiset_prod,← hx,Multiset.map_map,Multiset.map_map]
    change (∏ i,mark a (x i).Q) = _
    apply prod_congr rfl
    intro i hi
    exact marked_Q (ho _ (by rw [← hx];exact Multiset.mem_map_of_mem _ (mem_val.mpr hi)))
  rw [h,Polynomial.map_prod,Polynomial.prod_comp]
  change _ = ∏ i, (X-C (π (B-(x i).Q)))
  apply prod_congr rfl
  intro i hi
  have ht := ho (x i) (by rw [← hx];exact Multiset.mem_map_of_mem _ (mem_val.mpr hi))
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comp,X_comp,C_comp,
      tailQ,ht,map_sub,map_sub,map_sub,map_sub,map_sub,map_sub]
  ring

def centered (B : R) (x : RTree) : R := B-x.Q

theorem translated (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    (hd : D a = 0) (hh : CostLow D n (core l h)) (B : R) :
    rootsPoly (fun i => reduced D n (centered B (x i))) =
      rootsPoly (fun i => reduced D n (centered B (y i))) := by
  have he := mark_zero hd hh
  rw [core,map_sub,Polynomial.map_sub,sub_eq_zero] at he
  unfold centered
  rw [← mark_forest _ q.left p₀.left,← mark_forest _ q.right p₀.right,he]

def sumDiff (x y : Fin m → RTree) (f : RTree → R) :=
  (∑ i, f (x i)) - ∑ i, f (y i)

theorem power_cost (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    (hd : D a = 0) (hh : CostLow D n (core l h)) (B : R) (hj : j < m) :
    CostLow D n (sumDiff x y (fun z => (centered B z)^j)) := by
  rw [← reduced_eq,sumDiff,map_sub,map_sum,map_sum,sub_eq_zero]
  simp only [map_pow]
  exact Moments.powers_of_constant (x:=fun i => reduced D n (centered B (x i)))
    (y:=fun i => reduced D n (centered B (y i))) (a:=0) (by
    rw [translated q p₀ hd hh B,sub_self,map_zero]) hj

theorem power_precision (q : Pair a m s l h u v) (hd : D a = 0)
    (hc : ∀ x ∈ l, ∀ y ∈ h, CostLow D k (tailQ y - tailQ x)) :
    CostLow D (m*k) (core l h) := by
  obtain ⟨z,hz⟩ := q.exists_left
  have h₀ := dvd_eval (q.cost_delta D hz (hc z hz)) (cost D (p a))
  rw [transformed,cost_full] at h₀
  exact (q.cost_parts hd h₀).2

end StanleyM3.Cross
