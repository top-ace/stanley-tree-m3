module
public import StanleyM3.HFT.SpecialPartner
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem Separated.swap (h : Separated r j k l m) : Separated r j k m l where
  pos := h.pos
  two := h.two
  number := by rw [add_comm]; exact h.number
  disjoint := by rw [add_comm]; exact h.disjoint

variable [IsAlgClosed E]

theorem diagonal_impossible_left (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l) (ho : x.order = r) (hn : π x.U ≠ 0)
    (ht : (x.D.map π).IsRoot t) (hf : Descends (point π j t) (diagonal j)) : False := by
  have hl : ∀ y ∈ l, y ∈ l+m := fun y hy => Multiset.mem_add.mpr (.inl hy)
  have hm : ∀ y ∈ m, y ∈ l+m := fun y hy => Multiset.mem_add.mpr (.inr hy)
  have hx' := hl _ hx
  obtain ⟨z,hz,hz'⟩ := h.child hx' ho
  have hd : barred z ∣ (l.map (special r)).prod := by
    apply dvd_trans _ (in_prod (special r) hx)
    rw [special,ite_eq_left ho,stripped_eq]
    exact dvd_mul_of_dvd_right (in_prod barred hz) _
  obtain ⟨el,fl⟩ := models d hx' ho ht hl
  obtain ⟨em,fm⟩ := models d hx' ho ht hm
  rw [← fl,hf.poly (el.trans (d.eq.trans em.symm)),fm] at hd
  have hzm : z ∈ m := by
    obtain ⟨y,hy,⟨hey,hzy⟩|he⟩ := special_partner hz' h.two hd
    · have hne : x ≠ y := fun e => Multiset.disjoint_left.mp d.disj hx (e.symm ▸ hy)
      exact (h.disjoint x hx' ho y (hm _ hy) hey hne z hz hz' hzy).elim
    exact he.symm ▸ hy
  have hzD : z.D.map π ∣ (l.map D).prod.map π := by
    rw [d.eq]
    exact map_dvd (mapRingHom π) (in_prod D hzm)
  rw [Polynomial.map_multiset_prod,Multiset.map_map] at hzD
  obtain ⟨s,hs,hsd⟩ := trim (fun y : RTree => y.D.map π) (coprime_child hz hn) hzD
  have hs' : ∀ y ∈ s, y ∈ l+m := fun _ hy => hl _ (hs _ hy).1
  have hd' : z.D.map π ∣ (s.map D).prod.map π := by
    rw [Polynomial.map_multiset_prod,Multiset.map_map]; exact hsd
  obtain ⟨y,hy,⟨hey,hzy⟩|he⟩ := special_partner hz' h.two (whole_transfer d hx' ho ht hs' hf hz' hd')
  · exact h.disjoint x hx' ho y (hs' _ hy) hey (hs _ hy).2 z hz hz' hzy
  exact Multiset.disjoint_left.mp d.disj (hs y hy).1 (he ▸ hzm)

end StanleyM3.HFT.Low

namespace StanleyM3.HFT
open Low High Unused Polynomial RTree
variable {r j k : ℕ} {x y : RTree} {l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {π : R →+* E} {t : E}

/-- No irreducible difference in the lower field K(u) supplies a common
root. The conclusion does not require its leading coefficient to survive
specialization, or even a prescribed degree. -/
theorem irrdiff (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hy : y ∈ l+m) (ho' : y.order = r) (hne : x ≠ y)
    (hir : Irreducible ((y.D-x.D).map (coord π j)))
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) : False := by
  have hl := low_delta (short_of_max d.toSizes hx ho le_rfl)
    (short_of_max d.toSizes hy ho' le_rfl) ho ho' d.lt (common d x hx ho y hy ho')
  have hf := point_descends d.ind d.lt hne (ho.trans ho'.symm) hl hir ht ht'
  rcases Multiset.mem_add.mp hx with ha|ha
  · exact diagonal_impossible_left d h ha ho hn ht hf
  exact diagonal_impossible_left (data_swap d) h.swap ha ho hn ht hf

end StanleyM3.HFT
