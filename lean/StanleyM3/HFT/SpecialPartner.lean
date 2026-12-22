module
public import StanleyM3.HFT.Deformation
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem mapped_prod {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) {F : RTree → A[X]} {G : RTree → B[X]}
    (h : ∀ y ∈ s, (F y).map φ = G y) :
    (s.map F).prod.map φ = (s.map G).prod := by
  rw [Polynomial.map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl h)

theorem in_prod {A : Type} [CommRing A] (F : RTree → A) (hx : x ∈ s) :
    F x ∣ (s.map F).prod := by
  obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons,Multiset.prod_cons]
  exact dvd_mul_right _ _

theorem special_partner (hz : z.order = j) (hj : 2 ≤ j)
    (hd : barred z ∣ (s.map (special r)).prod) :
    ∃ y ∈ s, (y.order = r ∧ z ∈ y.children) ∨ z = y := by
  have hp := (barred_irr z).prime
  have he {w : RTree} (h : barred z ∣ barred w) : z = w :=
    barred_injective (eq_of_monic_of_associated (barred_monic _) (barred_monic _)
      (associated_of_dvd_dvd h ((barred_irr z).dvd_symm (barred_irr w) h)))
  obtain ⟨a,ha,h⟩ := hp.exists_mem_multiset_dvd hd
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
  refine ⟨y,hy,?_⟩
  unfold special at h
  split at h
  next ho =>
    rw [stripped_eq,hp.dvd_mul] at h
    rcases h with h|h
    · have := natDegree_le_of_dvd h X_ne_zero
      rw [barred_deg,natDegree_X] at this
      omega
    obtain ⟨b,hb,hb'⟩ := hp.exists_mem_multiset_dvd h
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hb
    exact .inl ⟨ho, (he hb').symm ▸ hw⟩
  exact .inr (he h)

omit [CharZero E] in
theorem coprime_child (hz : z ∈ x.children) (hn : π x.U ≠ 0) :
    IsCoprime (z.D.map π) (x.D.map π) := by
  have hd : z.D ∣ x.L := (dvd_mul_left _ _).trans (child_factor hz)
  obtain ⟨q,hq⟩ := hd
  refine ⟨-(C (π x.U)⁻¹ * q.map π),C (π x.U)⁻¹,?_⟩
  rw [D_eq x,hq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul]
  have he : C (π x.U)⁻¹ * C (π x.U) = (1 : E[X]) := by
    rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  linear_combination he

theorem trim {A : Type} [CommRing A] (F : RTree → A) {a : A} (hc : IsCoprime a (F x))
    (hd : a ∣ (s.map F).prod) :
    ∃ s' : Multiset RTree, (∀ y ∈ s', y ∈ s ∧ x ≠ y) ∧ a ∣ (s'.map F).prod := by
  classical
  let p := fun y => x ≠ y
  let l := s.filter p
  let m := s.filter (fun y => ¬p y)
  have he : l+m = s := Multiset.filter_add_not _ _
  have hcp : IsCoprime a (m.map F).prod := by
    have hm : ∀ y ∈ m, x = y := fun y hy => by
      simpa [p] using (Multiset.mem_filter.mp hy).2
    suffices all : ∀ n : Multiset RTree, (∀ y ∈ n, x = y) → IsCoprime a (n.map F).prod from all m hm
    intro n hn
    induction n using Multiset.induction_on with
    | empty => rw [Multiset.map_zero,Multiset.prod_zero]; exact ⟨0,1,by simp⟩
    | cons y m ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,← hn y (Multiset.mem_cons_self ..)]
      exact hc.mul_right (ih (fun _ hy => hn _ (Multiset.mem_cons_of_mem hy)))
  refine ⟨l,fun _ hy => Multiset.mem_filter.mp hy,hcp.dvd_of_dvd_mul_right ?_⟩
  rwa [← Multiset.prod_add,← Multiset.map_add,he]


variable [IsAlgClosed E]

theorem models (d : Data π r j l m)
    (hx : x ∈ l+m) (ho : x.order = r) (ht : (x.D.map π).IsRoot t)
    (hs : ∀ y ∈ s, y ∈ l+m) :
    (s.map (model r x)).prod.map (point π j t) = (s.map D).prod.map π ∧
    (s.map (model r x)).prod.map (diagonal j) = (s.map (special r)).prod := by
  have he (y : RTree) (hy : y ∈ s) : ((model r x y).map (point π j t) = y.D.map π ∧
      (model r x y).map (diagonal j) = special r y) := by
    apply model_at d.lt (short_of_max d.toSizes hx ho le_rfl) ho ht
    rcases d.split y (hs y hy) with ⟨he,hsy⟩|he
    · exact .inl ⟨he,hsy,common d x hx ho y (hs y hy) he⟩
    exact .inr he
  rw [Polynomial.map_multiset_prod π,Multiset.map_map]
  exact ⟨mapped_prod _ (fun y hy => (he y hy).1),mapped_prod _ (fun y hy => (he y hy).2)⟩

theorem whole_transfer (d : Data π r j l m)
    (hx : x ∈ l+m) (ho : x.order = r) (ht : (x.D.map π).IsRoot t)
    (hs : ∀ y ∈ s, y ∈ l+m) (hf : Descends (point π j t) (diagonal j))
    (hz : z.order = j) (hd : z.D.map π ∣ (s.map D).prod.map π) :
    barred z ∣ (s.map (special r)).prod := by
  have he {S : Type} [CommRing S] (φ : R →+* S) (a : S) :
      (z.D.map C).map (point φ j a) = z.D.map φ := by
    have hh : (point φ j a).comp C = φ.comp (cut j).toRingHom := by
      apply RingHom.ext
      intro b
      change ((C b).map _).eval a = _
      rw [Polynomial.map_C,eval_C]
    rw [Polynomial.map_map,hh,← Polynomial.map_map,cut_tree hz.le]
  obtain ⟨h₁,h₂⟩ := models d hx ho ht hs
  rw [← h₂,barred,← he barR 0]
  apply hf.dvd (z.D_monic.map C)
  rwa [h₁,he]

end StanleyM3.HFT.Low
