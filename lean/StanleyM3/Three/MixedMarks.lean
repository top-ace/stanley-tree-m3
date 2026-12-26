module
public import StanleyM3.Three.Marks

/-! Two-mark variations can occur only if one mark is new. The
second mark is bounded by the remaining weight after the contact. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem zero_mix (hx : x ∈ l+h) (hi : r ≤ i) (hi' : i ≤ a) (hj : z ≤ j) :
    Disjoint.mix i j x = 0 := by
  have := H.band.high
  rw [Disjoint.mix,quadratic_zero (q.maximal _ hx) (by omega) hi',map_zero]

theorem inside_close (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : r ≤ i) (hi' : i ≤ z)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    Close n (deriv i (Path.lower y P.b)) (deriv i (Path.lower x P.b)) := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [H.newSize]
    exact corr_local P hx hy hn hc
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have he := H.inside_eq hy hx (i := a-i-P.b) (by omega)
  rw [← local_deriv P hy,← local_deriv P hx,show a-(P.b+(a-i-P.b))=i by omega] at he
  rw [he]
  exact Close.refl ..

theorem mixed_close (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : i ∈ Icc r a) (hj : j ∈ Icc r a)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    Close n (Disjoint.mix i j y) (Disjoint.mix i j x) := by
  have ⟨hi,hi'⟩ := mem_Icc.mp hi
  have ⟨hj,hj'⟩ := mem_Icc.mp hj
  by_cases hi'' : z ≤ i
  · rw [Disjoint.mix,Disjoint.mix,MvPolynomial.pderiv_comm j i,MvPolynomial.pderiv_comm j i,
      quadratic_zero (q.maximal _ hx) (by have := H.band.high; omega) hj',
      quadratic_zero (q.maximal _ hy) (by have := H.band.high; omega) hj']
    exact Close.refl ..
  by_cases hj'' : z ≤ j
  · rw [H.zero_mix hx hi hi' hj'',H.zero_mix hy hi hi' hj'']
    exact Close.refl ..
  have := H.twice
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  exact twohigh_order H.trail hy hx (by omega) (by omega) (by omega) (by omega)
    (by omega) (hn.trans H.next.bounded) (H.inside_close hx hy hi (by omega) hn hc)
    (H.inside_close hx hy hj (by omega) hn hc)

theorem mixed_equal (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : i ∈ Icc r a) (hj : j ∈ Icc r a)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x))
    (hg : a-(i+j)<n) : Disjoint.mix i j y = Disjoint.mix i j x := by
  ext b : 2
  rcases lt_or_ge b n with hb|hb
  · exact (H.mixed_close hx hy hi hj hn hc).coeff hb
  rw [coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hx) i j).trans_lt (hg.trans_le hb)),
    coeff_eq_zero_of_natDegree_lt ((mix_bound (q.maximal _ hy) i j).trans_lt (hg.trans_le hb))]

theorem old_mixed (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : r < i) (hi' : i ≤ a) (hj : r < j) (hj' : j ≤ a) : Disjoint.mix i j y = Disjoint.mix i j x := by
  by_cases hi'' : z ≤ i
  · rw [Disjoint.mix,Disjoint.mix,MvPolynomial.pderiv_comm j i,MvPolynomial.pderiv_comm j i,
      quadratic_zero (q.maximal _ hx) (by have := H.band.high; omega) hj',
      quadratic_zero (q.maximal _ hy) (by have := H.band.high; omega) hj']
  by_cases hj'' : z ≤ j
  · rw [H.zero_mix hx hi.le hi' hj'',H.zero_mix hy hi.le hi' hj'']
  have := H.twice
  have := H.oldSize
  have := H.newSize
  have := H.room.outer
  have := H.room.second
  apply twohigh_eq H.trail hy hx (n := e) _ _ _ _ _ H.next.bounded _
  · have he := H.inside_eq hy hx (i := a-i-P.b) (by omega)
    rw [← local_deriv P hy,← local_deriv P hx,show a-(P.b+(a-i-P.b))=i by omega] at he
    rw [he]
    exact Close.refl ..
  · have he := H.inside_eq hy hx (i := a-j-P.b) (by omega)
    rw [← local_deriv P hy,← local_deriv P hx,show a-(P.b+(a-j-P.b))=j by omega] at he
    rw [he]
    exact Close.refl ..
  all_goals omega

end Frame

end StanleyM3.Three

