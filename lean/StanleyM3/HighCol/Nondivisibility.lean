module
public import StanleyM3.HighCol.AtSplit

/-! Nondivisibility of the first ordinary difference inside a single class.
The proof follows matched large children down to the edge of size r. Below
that edge the strict weight bound on the differentiated omitted polynomial
gives the contradiction at two separate weights of the varying segment. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
variable {d i j r n a h : ℕ} {F G H J L : R} {x y z u v w : RTree}

theorem Trace.impossible (ht : Trace d h L J x y)
    (hd : 0 < d) (hdr : d < r) (hh : 0 < h) (hL : Shape d r L)
    (hJ : J ≠ 0) (hs : x.order ≤ r+d) : False := by
  induction x using RTree.induction generalizing y with
  | h s ih =>
    obtain ⟨u, v, z, w, he, rfl, ho, hz, hu, hu'⟩ := ht.pair hd hdr hh hL hJ hs
    have hc : z ∈ s := by
      rw [← children_node s, he, children_link]
      exact Multiset.mem_cons_self ..
    have hl := child_lt (show z ∈ (node s).children from by simpa)
    rw [he] at ht
    rcases hz.eq_or_lt with h' | h'
    · exact ht.no_split hd hdr hL hJ h'.symm (ho.symm.trans h'.symm) hu' hu.symm
    exact ih z hc (ht.descend hd hdr hL h' hu' (hu.symm.trans_le hu') ho) (hl.le.trans hs)

theorem small_partial (hd : 0 < d) (ho : x.order = y.order) (hs : x.order ≤ r+d)
    (n : ℕ) : (wt (pderiv r (part d n (x.P-y.P)))).natDegree < d := by
  have hb := (part_degree_lt d n ho).trans_le hs
  suffices (wt (pderiv r (part d n (x.P-y.P)))).natDegree ≤ d-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e := Connected.pderiv_layer (part d n (x.P-y.P)) (i+r) r
  rw [ite_eq_left (by omega), Nat.add_sub_cancel,
    show layer (part d n (x.P-y.P)) (i+r) = 0 from
      coeff_eq_zero_of_natDegree_lt (hb.trans_le (by omega)), map_zero] at e
  exact e.symm

theorem leading_P (d : ℕ) (ho : x.order = y.order) (hne : x ≠ y) :
    ∃ h, Near d (h+1) x.P y.P ∧
      (entry d x - entry d y).trailingCoeff = part d (h+1) (x.P-y.P) ∧
      part d (h+1) (x.P-y.P) ≠ 0 := by
  let f := entry d x - entry d y
  have hn : f ≠ 0 := sub_ne_zero.mpr (mt (entry_injective ho).mp hne)
  have ht : f = cost d (x.Q-y.Q) := tail_diff ho d
  have hh := trailingCoeff_ne_zero.mpr hn
  have h0 : f.natTrailingDegree ≠ 0 := by
    intro he
    apply hh
    rw [trailingCoeff, he]
    simp [f, entry_zero]
  obtain ⟨h, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hq : Near d (h+1) x.Q y.Q := by
    intro i hi
    have hz := coeff_eq_zero_of_lt_natTrailingDegree (p := f) (n := i) (by omega)
    rw [ht, map_sub, coeff_sub, sub_eq_zero] at hz
    exact hz
  have hp := hq.toP ho
  have he : f.trailingCoeff = part d (h+1) (x.P-y.P) := by
    rw [trailingCoeff, hd, ht]
    exact hp.leading_Q ho
  exact ⟨h, hp, he, he.symm.trans_ne hh⟩

theorem nondivisibility (hd : 0 < d) (hdr : d < r) (hL : Shape d r L)
    (ho : x.order = y.order) (hs : x.order ≤ r+d)
    (hc : number x r = number y r) (hne : x ≠ y) :
    ¬ L ∣ (entry d x - entry d y).trailingCoeff := by
  intro hdiv
  obtain ⟨h, hp, he, hn⟩ := leading_P d ho hne
  rw [he] at hdiv
  let J := pderiv r (part d (h+1) (x.P-y.P))
  have hj : ∀ i, d ≤ i → pderiv i J = 0 :=
    fun i hi => Connected.pderiv_of_degree ((small_partial hd ho hs _).trans_le hi)
  have hf := linear_factor hL.monic (hj r hdr.le) hdiv
  have hJ : J ≠ 0 := fun h => hn (hf.trans (mul_eq_zero_of_right L h))
  have hh : 0 < h := by
    by_contra! hh
    have h0 := Nat.eq_zero_of_le_zero hh
    apply hJ
    unfold J
    rw [h0, deriv_part hd hdr.le, map_sub, part_sub, deriv_P_const, deriv_P_const, hc, sub_self]
  have ht : Trace d h L J x y := by
    refine ⟨ho, hp, ?_⟩
    intro i hi
    change part d (h+1) (x.P-y.P) = L * J at hf
    rw [hf, pderiv_mul, hj i hi, mul_zero, add_zero]
  exact ht.impossible hd hdr hh hL hJ hs

end StanleyM3.HighCol
