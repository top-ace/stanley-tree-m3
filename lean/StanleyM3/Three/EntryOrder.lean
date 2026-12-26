module
public import StanleyM3.Three.Quadratic

/-! First-order agreement of the whole free difference follows
from the linear and mixed bounds in the selected window. -/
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

theorem free_order_of_marks (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n ≤ k)
    (hs : S ⊆ Icc r a)
    (hl : ∀ i ∈ S, Close n (deriv i y) (deriv i x))
    (hm : ∀ i ∈ S, ∀ j ∈ S, Close n (Disjoint.mix i j y) (Disjoint.mix i j x)) :
    X^n ∣ free S (y.Q-x.Q) := by
  apply free_order
  · rw [map_sub]
    exact geom_close ((q.failure.prefix.qagree q.toPair (by have := q.half;omega) hy hx).mono hn)
  · intro i hi
    rw [map_sub,map_sub]
    exact hl i hi
  · intro i hi j hj
    rw [map_sub,map_sub,map_sub]
    exact hm i hi j hj
  intro i hi j hj b hb
  have := (mem_Icc.mp (hs hi)).1
  have := (mem_Icc.mp (hs hj)).1
  have := (mem_Icc.mp (hs hb)).1
  have := H.band.triple
  have := H.band.big
  rw [map_sub,map_sub,map_sub,cubic_zero (q.maximal _ hy) (by omega) (by omega),
    cubic_zero (q.maximal _ hx) (by omega) (by omega),sub_zero]

theorem erase_new (hx : x ∈ l+h) (hy : y ∈ l+h) :
    X^e ∣ free ((Icc r a).erase r) (y.Q-x.Q) := by
  have hn := (H.next.bounded.trans_lt H.trail.geo_lt).le
  apply H.free_order_of_marks hx hy hn (erase_subset ..)
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_erase.mp hi
    have := mem_Icc.mp hi'
    exact H.middle_all hx hy (by omega) this.2
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_erase.mp hi
  obtain ⟨hj,hj'⟩ := mem_erase.mp hj
  have := mem_Icc.mp hi'
  have := mem_Icc.mp hj'
  rw [H.old_mixed hx hy (i := i) (j := j) (by omega) (by omega) (by omega) (by omega)]
  exact Close.refl ..

omit H in
theorem difference (q : Alpha a 3 s c k l h u v) (hx : x ∈ l+h) (hy : y ∈ l+h) (S : Finset ℕ) :
    entries S y-entries S x = free S (y.Q-x.Q) := by
  rw [entries,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right]

theorem off_dvd (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n < e) :
    p r ∣ (free (Icc r a) (y.Q-x.Q)).coeff n :=
  factor_at r (mono_dvd (H.erase_new hx hy) hn)

theorem derivative_of_close (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    Close n (deriv r y) (deriv r x) := by
  rw [H.subsequent hx,H.subsequent hy]
  exact ((B_difference H.trail H.room H.next.bounded hx hy).mono hn).dvd
    (dvd_mul_of_dvd_right hc _)

theorem all_close (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ e) (hc : Close n (P.corrected e y) (P.corrected e x)) :
    X^n ∣ free (Icc r a) (y.Q-x.Q) := by
  refine H.free_order_of_marks hx hy (hn.trans (H.next.bounded.trans_lt H.trail.geo_lt).le)
    (Subset.refl _) ?_ (fun _ hi _ hj => H.mixed_close hx hy hi hj hn hc)
  intro i hi
  have hi := mem_Icc.mp hi
  rcases hi.1.eq_or_lt with rfl|hh
  · exact H.derivative_of_close hx hy hn hc
  exact (H.middle_all hx hy hh hi.2).mono hn

end Frame

end StanleyM3.Three

