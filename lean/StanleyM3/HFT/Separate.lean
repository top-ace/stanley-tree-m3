module
public import StanleyM3.HFT.Absent
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

structure Separated (r j k : ℕ) (l m : Multiset RTree) : Prop where
  pos : 0 < k
  two : 2 ≤ j
  number : ∀ x ∈ l+m, x.order = r → count j x.children = k
  disjoint : ∀ x ∈ l+m, x.order = r → ∀ y ∈ l+m, y.order = r → x ≠ y →
    ∀ z ∈ x.children, z.order = j → z ∉ y.children

theorem Separated.child (h : Separated r j k l m) (hx : x ∈ l+m) (ho : x.order = r) :
    ∃ z ∈ x.children, z.order = j := by
  by_contra! bad
  exact h.pos.ne' ((h.number x hx ho).symm.trans (count_zero.mpr bad))

theorem separate [IsAlgClosed E] (d : Data π r j l m) (h : 2*j < r)
    (ha : Attained r j l m) (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0) :
    ∃ k, Separated r j k l m := by
  obtain ⟨x,hx,ho,z,hz,hz'⟩ := some_present d ha
  let k := count j x.children
  have hp : 0 < k := Nat.pos_of_ne_zero (fun e => count_zero.mp e z hz hz')
  have hh (a) (ha : a ∈ l+m) (he : a.order = r) : count j a.children = k :=
    common_count d h ha he hx ho
  have hs (a) (ha : a ∈ l+m) (he : a.order = r)
      (b) (hb : b ∈ l+m) (hf : b.order = r) (hne : a ≠ b) : ∀ z ∈ a.children, z.order = j → z ∉ b.children :=
    fun (z : RTree) (hz : z ∈ a.children) (ho : z.order = j) =>
      separated hne (he.trans hf.symm) (common d b hb hf a ha he) hz ho
  refine ⟨k,hp,?_,hh,hs⟩
  by_contra! hj
  obtain ⟨t,ht⟩ := root_exists π x
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,_⟩|he
  · have hch : ∃ w ∈ y.children, w.order = j := by
      by_contra! hall
      exact hp.ne' ((hh y hy he).symm.trans (count_zero.mpr hall))
    obtain ⟨w,hw,hw'⟩ := hch
    have ew := (Small.class1 z (by omega)).trans (Small.class1 w (by omega)).symm
    exact hs x hx ho y hy he hne z hz hz' (ew.symm ▸ hw)
  have ey := (Small.class1 y (by omega)).trans (Small.class1 z (by omega)).symm
  exact child_not_root (hn _ ho) hz ht (ey ▸ ht')

end StanleyM3.HFT.Low

namespace StanleyM3.HFT
open Low High Unused

/-- Presence and separation of maximal children. -/
theorem separateHFT {f : R} {r j : ℕ} {l m : Multiset RTree}
    (hf : Factor f r) (b : Bags f r l m) (hs : Sizes r j l m)
    (h : 2*j < r) (ha : Attained r j l m) : ∃ k, Separated r j k l m := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  exact separate (from_bags hf b hs φ φ.injective) h ha
    (fun x ho => (map_ne_zero_iff φ φ.injective).mpr (b.nonzero x ho))

end StanleyM3.HFT
