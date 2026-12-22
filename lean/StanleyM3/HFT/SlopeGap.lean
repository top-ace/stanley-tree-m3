module
public import StanleyM3.HFT.Bisection
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

omit [CharZero E] in
theorem equal_cores {a b : E}
    (hi : Independent π (2*j)) (hj : 0 < j) (hx : V.order = j) (hy : W.order = j)
    (he : (S π V a - S π W b).natDegree = 0) : V = W := by
  have hd := eq_C_of_natDegree_eq_zero he
  rw [coeff_sub,(slope_info _ _ _).2.2,(slope_info _ _ _).2.2,S,S,map_sub] at hd
  apply core_inj (hx.trans hy.symm)
  apply low_equal hi (by omega : j < 2*j) (low_core (fun _ ha => (child_lt ha).le.trans hx.le))
    (low_core (fun _ ha => (child_lt ha).le.trans hy.le))
  linear_combination hd

omit [CharZero E] in
theorem same_child (hi : Independent π (2*j)) (hj : 0 < j) (hx : x.order = 2*j)
    (h : WithChild j x Z V) (g : WithChild j y Y V)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i) : x = y := by
  have hd := diff_degree π ht
  have he : x.D.map π - y.D.map π =
      V.L.map π * (Z.D.map π-Y.D.map π) + C (π x.U-π y.U) := by
    rw [D_decompose h,D_decompose g,map_sub]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]; ring
  rw [he,natDegree_add_C] at hd
  have hz : Z = Y := by
    apply equal_cores (a := π Z.U) (b := π Y.U) hi hj h.1 g.1
    have hh : (Z.D.map π-Y.D.map π).natDegree = 0 := by
      by_cases h₀ : Z.D.map π-Y.D.map π = 0
      · rw [h₀,natDegree_zero]
      rw [natDegree_mul (V.L_monic.map π).ne_zero h₀,
        V.L_monic.natDegree_map,RTree.L_degree,half_order h hx] at hd
      omega
    rw [D_eq,D_eq,Polynomial.map_add,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C] at hh
    exact hh
  have hh : x.children = y.children := by rw [h.2,g.2,hz]
  simpa using congrArg node hh

variable [IsAlgClosed E]

theorem slope_gap (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : WithChild j x Z V) (g : WithChild j y Y W) (hne : x ≠ y) :
    0 < (slope π j x V-slope π j y W).natDegree ∧
    (slope π j x V-slope π j y W).natDegree < j := by
  have hv := half_order h ho
  have hw := half_order g ho'
  have hs := bisect_shape π h ho
  have hs' := bisect_shape π g ho'
  refine ⟨?_,den_bound hs.mb hs'.mb hs.db hs'.db d.pos⟩
  by_contra! he
  have hd := natDegree_map (p := slope π j x V-slope π j y W) (algebraMap (lower π (j-1)) E)
  rw [Polynomial.map_sub,slope_map π x hv,slope_map π y hw,Nat.eq_zero_of_le_zero he] at hd
  obtain rfl := equal_cores d.ind d.pos hv hw hd
  exact hne (same_child d.ind d.pos ho h g (common d y hy ho' x hx ho))

theorem num_bound (d : Data π (2*j) j l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (ho : x.order = 2*j) (ho' : y.order = 2*j) :
    (partA π j y - partA π j x).natDegree ≤ j := by
  rw [partA,partA,← Polynomial.map_sub]
  exact natDegree_map_le.trans (num_le (common d y hy ho' x hx ho))
end StanleyM3.HFT.Half
