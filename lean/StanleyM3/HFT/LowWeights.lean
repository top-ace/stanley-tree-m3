module
public import StanleyM3.HFT.Differentiate
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}

theorem cut_below {a : R} (ha : Below (n+1) a) (hh : cut r a = a) (hn : n ≤ r) :
    cut n a = a := by
  let φ : R →ₐ[ℚ] R := MvPolynomial.aeval fun i => if i ≤ n then p i else 0
  have he : φ.comp (cut r) = cut n := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases h : 1 ≤ k ∧ k ≤ r
    · rw [AlgHom.comp_apply,cut_p h.1 h.2]
      simp [φ,cut,p,h.1]
    have h' : ¬ (1 ≤ k ∧ k ≤ n) := by omega
    simp [AlgHom.comp_apply,cut,p,h,h']
  have hf := ha φ (by intro i hi; simp [φ,p,show i ≤ n by omega])
  rwa [← he,AlgHom.comp_apply,hh]

theorem cut_high (x : RTree) (hr : x.order ≤ r) (hn : n ≤ r) (hi : x.order ≤ n+i) :
    cut n (x.D.coeff i) = x.D.coeff i := by
  by_cases he : i ≤ x.order
  · apply cut_below _ _ hn
    · rw [D_coeff x he]
      exact layer_below _ (by omega)
    exact (coeff_map _ _).symm.trans
      (congrArg (fun f : R[X] => f.coeff i) (cut_tree hr))
  rw [coeff_eq_zero_of_natDegree_lt (by rw [D_degree]; omega),map_zero]

theorem theta_cut (hx : x.order = r) (hj : j < r) (hh : r < 2*j)
    (hn : r-j ≤ n) (hu : n ≤ r) : cut n (theta j x) = theta j x := by
  have he := cut_high x hx.le hu (i := j) (by omega)
  rwa [D_eq,coeff_add,coeff_C,ite_eq_right (show j ≠ 0 by omega),add_zero] at he

def aa (π : R →+* E) (j : ℕ) (x : RTree) := (High.A j x).map π
def bb (π : R →+* E) (j : ℕ) (x V : RTree) := V.D.map π + C (π (theta j x))

theorem high_aa (π : R →+* E) (hx : x.order = 2*n) (hj : n < j) (hi : n ≤ i) :
    (aa π j x).coeff i ∈ lower π n := by
  have h₁ := cut_high x (r := j+2*n) (n := j-1) (i := i) (by omega) (by omega) (by omega)
  have h₂ := cut_high x (r := 2*n) (n := n) (i := i) hx.le (by omega) (by omega)
  rw [aa,High.A,coeff_map,coeff_map] 
  change π (cut (j-1) (x.D.coeff i)) ∈ _
  rw [h₁]
  exact h₂ ▸ low_mem π n (x.D.coeff i)

theorem low_D (π : R →+* E) (hv : V.order ≤ n) : Over (lower π n) (V.D.map π) := by
  intro k
  rw [coeff_map]
  have he := cut_high V hv le_rfl (i := k) (by omega)
  exact he ▸ low_mem π n (V.D.coeff k)

theorem low_bb (π : R →+* E) (hx : x.order = 2*n) (hj : n < j) (hj' : j < 2*n)
    (hv : V.order = 2*n-j) : Over (lower π n) (bb π j x V) := by
  have he := theta_cut hx hj' (by omega) (n := n) (by omega) (by omega)
  exact (low_D π (by omega : V.order ≤ n)).add (Over.const (he ▸ low_mem π _ _))

structure Vertex (π : R →+* E) (n j : ℕ) (c β γ : E) (x V : RTree) (P Q : E[X]) : Prop where
  hj : n < j
  hj' : j < 2*n
  order : x.order = 2*n
  short : Short j x
  child : ∃ z, WithChild j x z V
  form : Form n c β γ (aa π j x) (bb π j x V) P Q

omit [CharZero E]
theorem Vertex.size (h : Vertex π n j c β γ x V P Q) : V.order = 2*n-j := by
  obtain ⟨_,hz⟩ := h.child
  have := upper_order hz
  have := h.order
  omega

theorem Vertex.slope (h : Vertex π n j c β γ x V P Q) :
    (bb π j x V).Monic ∧ (bb π j x V).natDegree = 2*n-j := by
  have hd : (C (π (theta j x))).natDegree < (V.D.map π).natDegree := by
    rw [natDegree_C,V.D_monic.natDegree_map,D_degree]
    exact V.order_pos
  exact ⟨(V.D_monic.map π).add_of_left (degree_lt_degree hd),
    (natDegree_add_eq_left_of_natDegree_lt hd).trans (by
      rw [V.D_monic.natDegree_map,D_degree,h.size])⟩

theorem Vertex.flip (h : Vertex π n j c β γ x V P Q) :
    Vertex π n j (-c) β γ x V Q P :=
  ⟨h.hj,h.hj',h.order,h.short,h.child,h.form.flip⟩

theorem Vertex.sum_cap (h : Vertex π n j c β γ x V P Q) : (P+Q).natDegree + j ≤ n+n := by
  have hd := h.slope.2
  have := h.hj'
  rw [h.form.sum]
  have he := (natDegree_C_mul_le (c^2) (bb π j x V+C β)).trans (natDegree_add_le _ _)
  rw [natDegree_C,hd] at he
  omega

theorem Vertex.expand (h : Vertex π n j c β γ x V P Q) :
    x.D.map π = aa π j x + C (π (p j)) * bb π j x V + C (π (translated (2*n) j x)) := by
  obtain ⟨z,hz⟩ := h.child
  have := h.hj
  have := h.order
  rw [child_form h.short hz (by omega),h.order]
  simp only [aa,bb,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]

end StanleyM3.HFT.Eliminate
