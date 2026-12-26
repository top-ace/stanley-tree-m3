module
public import StanleyM3.Path.Convolution

/-! At a first failure the lower part of the mark determines both the presence
of the current position and its upper type. Equality of the full mark then
determines the current layer as well. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree M3
open scoped Classical

variable {x y : RTree} {j k L : ℕ}

/-- Absence is recorded separately from all present upper trees. -/
def code (x : RTree) (j : ℕ) : Option RTree :=
  if Present x j then some (upper x j) else none

def extra (x : RTree) (j : ℕ) : R :=
  if Present x j then (upper x j).Q else 0

theorem code_eq_iff : code x j = code y j ↔
    (Present x j ↔ Present y j) ∧ (Present x j → upper x j = upper y j) := by
  by_cases hx : Present x j <;> by_cases hy : Present y j <;> simp [code, hx, hy]

theorem extra_eq (h : code x j = code y j) : extra x j = extra y j := by
  obtain ⟨he, hu⟩ := code_eq_iff.mp h
  by_cases hx : Present x j
  · simp [extra, hx, he.mp hx, hu hx]
  simp [extra, hx, mt he.mpr hx]

theorem extra_zero (x : RTree) (j : ℕ) :
    layer (extra x j) 0 = if Present x j then 1 else 0 := by
  rw [extra]
  split
  · exact (bounds _).2
  simp [layer]

theorem extra_test (hj : 0 < j) :
    Agree j (extra x j) (extra y j) ↔ code x j = code y j := by
  refine ⟨fun he => ?_, fun h => by rw [extra_eq h]; exact Agree.refl _ _⟩
  have hz := he 0 hj
  rw [extra_zero, extra_zero] at hz
  have hp : Present x j ↔ Present y j := by
    by_cases hx : Present x j <;> by_cases hy : Present y j <;> simp_all only [↓reduceIte,
      one_ne_zero, zero_ne_one, iff_self]
  refine code_eq_iff.mpr ⟨hp, ?_⟩
  intro hx
  have hy := hp.mp hx
  rw [extra, extra, ite_eq_left hx, ite_eq_left hy] at he
  have h₁ := truncate_Q (upper x j)
  have h₂ := truncate_Q (upper y j)
  rw [hx.upper_order hj] at h₁
  rw [hy.upper_order hj] at h₂
  exact P_injective (((h₁.symm.trans he).trans h₂).eq_of_bound
    ((upper x j).P_degree.trans_eq (hx.upper_order hj))
    ((upper y j).P_degree.trans_eq (hy.upper_order hj)))

theorem upper_low (x : RTree) {i : ℕ} (hi : i < j) :
    layer (layer x.P j) i = 0 := by
  rw [layer, layer_pure, Polynomial.coeff_C_mul_X_pow, ite_eq_right hi.ne]

theorem SameThrough.first_eq (h : SameThrough x y (j-1)) (hj : 0 < j)
    (hb : 2*j < x.order) (he : Agree j x.P y.P) :
    E x j - E y j = (layer x.P j - layer y.P j) + (extra x j - extra y j) := by
  rw [firstmark x hj hb, firstmark y hj (hb.trans_eq h.order), h.earlier_eq hb he, extra, extra]
  ring

theorem SameThrough.mark_test (h : SameThrough x y (j-1)) (hj : 0 < j)
    (hb : 2*j < x.order) (he : Agree j x.P y.P) :
    Agree j (E x j) (E y j) ↔ code x j = code y j := by
  rw [← extra_test hj, ← agree_sub, ← agree_sub (F := extra x j) (G := extra y j),
    h.first_eq hj hb he]
  have hz : Agree j (layer x.P j - layer y.P j) 0 :=
    agree_sub.mpr fun _ hi => (upper_low x hi).trans (upper_low y hi).symm
  have ht := hz.add (Agree.refl j (extra x j - extra y j))
  rw [zero_add] at ht
  exact ⟨ht.symm.trans, ht.trans⟩

theorem SameThrough.full_mark (h : SameThrough x y (j-1)) (hj : 0 < j)
    (hb : 2*j < x.order) (he : Agree j x.P y.P) :
    E x j = E y j ↔ code x j = code y j ∧ layer x.P j = layer y.P j := by
  have hd := h.first_eq hj hb he
  constructor
  · intro hh
    have hc := (h.mark_test hj hb he).mp (by rw [hh]; exact Agree.refl _ _)
    rw [hh, sub_self, extra_eq hc, sub_self, add_zero] at hd
    exact ⟨hc, sub_eq_zero.mp hd.symm⟩
  rintro ⟨hc, hl⟩
  rw [hl, sub_self, extra_eq hc, sub_self, zero_add] at hd
  exact sub_eq_zero.mp hd

theorem sameThrough_iff (ho : x.order = y.order) :
    SameThrough x y L ↔ ∀ j ≤ L, 0 < j → code x j = code y j := by
  refine ⟨fun h j hj hp => code_eq_iff.mpr ⟨h.present _ hj, h.upper _ hj hp⟩, ?_⟩
  intro h
  refine ⟨ho, ?_, fun j hj hp => (code_eq_iff.mp (h _ hj hp)).2⟩
  intro j hj
  by_cases h0 : j = 0
  · simp [h0, present_zero]
  exact (code_eq_iff.mp (h _ hj (Nat.pos_of_ne_zero h0))).1

theorem marks_through (ho : x.order = y.order) (hb : 2*L < x.order) :
    (∀ j ≤ L, E x j = E y j) ↔ SameThrough x y L ∧ Agree (L+1) x.P y.P := by
  induction L with
  | zero =>
    have hs : SameThrough x y 0 :=
      (sameThrough_iff ho).mpr (fun _ h h' => by omega)
    have ha : Agree (0+1) x.P y.P := by
      intro j hj
      rw [show j = 0 by omega, P_zero, P_zero]
    exact ⟨fun _ => ⟨hs, ha⟩, fun _ j hj => by rw [show j=0 by omega, E_zero, E_zero]⟩
  | succ L ih =>
    have hp : 0 < L+1 := by omega
    constructor
    · intro h
      obtain ⟨hs, ha⟩ := (ih (by omega)).mp fun j hj => h j (by omega)
      obtain ⟨hc, hl⟩ := (hs.full_mark hp hb ha).mp (h _ le_rfl)
      refine ⟨(sameThrough_iff ho).mpr ?_, ?_⟩
      · intro j hj hj'
        rcases hj.eq_or_lt with rfl | hlt
        · exact hc
        exact (sameThrough_iff ho).mp hs j (by omega) hj'
      intro j hj
      by_cases he : j = L+1
      · rwa [he]
      exact ha j (by omega)
    rintro ⟨hs, ha⟩ j hj
    have hs' := hs.mono (show L ≤ L+1 by omega)
    have ha' := ha.mono (show L+1 ≤ L+1+1 by omega)
    rcases hj.eq_or_lt with rfl | hlt
    · exact (hs'.full_mark hp hb ha').mpr
        ⟨(sameThrough_iff ho).mp hs _ le_rfl hp, ha _ (by omega)⟩
    exact (ih (by omega)).mpr ⟨hs',ha'⟩ _ (by omega)

end StanleyM3.Path
