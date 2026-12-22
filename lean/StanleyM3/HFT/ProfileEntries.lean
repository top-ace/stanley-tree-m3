module
public import StanleyM3.HFT.SeriesInverse

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

def parts (x : RTree) (i : ℕ) := if i < x.order then piece x i else 0
def entries (inverse : Bool) (x : RTree) :=
  if inverse then invSeq (parts x) else parts x

theorem embed_parts (x : RTree) (i : ℕ) : embed (parts x i) = layer x.P i := by
  unfold parts
  split
  · next h => exact embed_piece _ h.le
  next h =>
    rw [map_zero,layer,Polynomial.coeff_eq_zero_of_natDegree_lt (x.P_degree.trans_le (le_of_not_gt h))]

theorem parts_zero (x : RTree) : parts x 0 = 1 := by
  apply injective
  rw [embed_parts,P_zero,map_one]

theorem entries_zero (v : Bool) (x : RTree) : entries v x 0 = 1 := by
  cases v
  · exact parts_zero _
  change invSeq _ 0 = _
  rw [inv_rec,ite_eq_left rfl]

theorem embed_entries (v : Bool) (x : RTree) (i : ℕ) :
    embed (entries v x i) =
    if v then coeff i ((wt x.P : R⟦X⟧).invOfUnit 1) else layer x.P i := by
  have e : mk (embed ∘ parts x) = (wt x.P : R⟦X⟧) := by
    ext n
    rw [coeff_mk,Function.comp_apply,embed_parts,Polynomial.coeff_coe]; rfl
  cases v
  · exact embed_parts _ _
  change embed (invSeq _ i) = coeff i _
  rw [inv_natural,invSeq,e]

theorem series_unit (x : RTree) :
    (wt x.P : R⟦X⟧) * (wt x.P : R⟦X⟧).invOfUnit 1 = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
  exact P_zero _

theorem entries_pure (v : Bool) (x : RTree) (i : ℕ) : Pure i (embed (entries v x i)) := by
  cases v
  · rw [embed_entries]; exact layer_pure _ _
  change Pure _ (embed (invSeq _ _))
  rw [inv_natural]
  apply inv_pure
  intro j
  rw [Function.comp_apply,embed_parts]
  exact layer_pure _ _

theorem recover (π : Z →+* A) (v : Bool) (ho : x.order = y.order)
    (h : ∀ i, 1 ≤ i → i < x.order → π (entries v x i) = π (entries v y i)) :
    ∀ i < x.order, π (piece x i) = π (piece y i) := by
  have hh (i : ℕ) (hi : i < x.order) : π (entries v x i) = π (entries v y i) := by
    by_cases h₀ : i = 0
    · rw [h₀,entries_zero,entries_zero]
    exact h _ (Nat.pos_of_ne_zero h₀) hi
  have he : ∀ i < x.order, π (parts x i) = π (parts y i) := by
    cases v
    · exact hh
    exact inv_cancel π (parts_zero x) (parts_zero y) hh
  intro i hi
  simpa only [parts,ite_eq_left hi,ite_eq_left (hi.trans_eq ho)] using he i hi

theorem distinguish (v : Bool) (hne : x ≠ y) (ho : x.order = y.order) :
    ∃ i, 1 ≤ i ∧ i < x.order ∧ entries v x i ≠ entries v y i := by
  by_contra! h
  exact hne (separated_pieces (ZMod 2) ho (recover _ v ho (fun i hi hi' => by rw [h i hi hi'])))

theorem divisor (v : Bool) (ho : x.order = y.order) {F : Z}
    (h : ∀ i, 1 ≤ i → i < x.order → F ∣ entries v x i - entries v y i) :
    embed F ∣ x.P-y.P := by
  have he := recover (residue (embed F) |>.comp embed) v ho (by
    intro i hi hi'
    rw [RingHom.comp_apply,RingHom.comp_apply,residue_eq,← map_sub]
    exact map_dvd embed (h i hi hi'))
  rw [← residue_eq,expand x.P_degree,expand y.P_degree,← ho,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  rw [← embed_piece x hh.le,← embed_piece y (hh.trans_eq ho).le]
  exact he _ hh


theorem odd_label (v : Bool) (hne : x ≠ y) (ho : x.order = y.order) {F : Z}
    (h : ∀ i, 1 ≤ i → i < x.order → F ∣ entries v x i - entries v y i) :
    shade F ≠ 0 := by
  obtain ⟨i,hi,hi',hd⟩ := distinguish v hne ho
  have hg : Pure i (embed (entries v x i - entries v y i)) := by
    rw [map_sub,Pure,map_sub,entries_pure,entries_pure,map_sub,sub_mul]
  have hn := (map_ne_zero_iff embed injective).mpr (sub_ne_zero.mpr hd)
  intro hz
  let φ := rho (ZMod 2)
  have hf : φ F = 0 := parity_factor hne ho hg hn (map_dvd embed (h i hi hi')) (divisor v ho h) hz
  apply hne
  apply separated_pieces (ZMod 2) ho
  apply recover φ v ho
  intro j hj hj'
  rw [← sub_eq_zero,← map_sub]
  obtain ⟨A,hA⟩ := h j hj hj'
  rw [hA,map_mul,hf,zero_mul]

end StanleyM3.HFT.Profiles
