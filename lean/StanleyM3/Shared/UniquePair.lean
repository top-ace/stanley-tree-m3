module
public import StanleyM3.Shared.CommonFactor

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree Finset
open scoped Classical
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}
variable {g : Data a m s k l h u}

theorem single_collision {A B : Type*} (S : Finset A) (f : A → B)
    (hh : (S.image f).card+1=S.card)
    {a b : A} (ha : a∈S) (hb : b∈S) (hab : a≠b) (he : f a=f b)
    {c d : A} (hc : c∈S) (hd : d∈S) (hcd : c≠d) (he' : f c=f d) :
    s(c,d)=s(a,b) := by
  have h₁ : (S.erase a).image f = S.image f := by
    apply Subset.antisymm (image_mono f (erase_subset ..))
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    by_cases h : j=a
    · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hab.symm,hb⟩,he.symm.trans (congrArg f h.symm)⟩
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨h,hj⟩,rfl⟩
  have hu : Set.InjOn f ↑(S.erase a) :=
    card_image_iff.mp (by rw [h₁,card_erase_of_mem ha];omega)
  have h₂ : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  rw [Sym2.eq_iff]
  by_cases h : c=a
  · subst c
    exact .inl ⟨rfl,hu (mem_erase.mpr ⟨hcd.symm,hd⟩) h₂ (he'.symm.trans he)⟩
  have h₃ := mem_erase.mpr ⟨h,hc⟩
  by_cases h' : d=a
  · subst d;exact .inr ⟨hu h₃ h₂ (he'.trans he),rfl⟩
  exact (hcd (hu h₃ (mem_erase.mpr ⟨h',hd⟩) he')).elim

/-- The coalescing pair, viewed as an unordered pair of actual branches. -/
def merges (g : Data a m s k l h u) (z : Z) (p : Sym2 RTree) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, x≠y ∧ z ∣ g.beta x - g.beta y ∧ p=s(x,y)

theorem Collision.unique_pair {K : Type} [Field K] [CharZero K]
    {φ : Z →+* K} {z : Z} (q : Collision g φ z) : ∃! p, merges g z p := by
  obtain ⟨x,hx,y,hy,hne,hφ⟩ := q.repeat_label
  obtain ⟨n,j,w⟩ := q.initial_layer
  have hc := w.one_pair.2.trans g.lenL.symm
  have hn := Multiset.Nodup.of_map _ g.simple
  rw [Data.colors,nodes,Multiset.toFinset_map,← Multiset.toFinset_card_of_nodup hn] at hc
  refine ⟨s(x,y),⟨x,hx,y,hy,hne,(q.zero_iff _).mp (by rw [map_sub,hφ,sub_self]),rfl⟩,?_⟩
  rintro _ ⟨b,hb,c,hc',hne',hd,rfl⟩
  have hh := (q.zero_iff _).mpr hd
  rw [map_sub,sub_eq_zero] at hh
  exact single_collision _ _ hc (Multiset.mem_toFinset.mpr hx) (Multiset.mem_toFinset.mpr hy)
    hne hφ (Multiset.mem_toFinset.mpr hb) (Multiset.mem_toFinset.mpr hc') hne' hh

theorem Data.onepair_for (g : Data a m s k l h u) {z : Z} (hz : EvenPrime z)
    (hx : x∈l) (hy : y∈l) (hn : x≠y) (hd : z ∣ g.beta x-g.beta y) :
    z ∣ g.G ∧ (∃! p,merges g z p) ∧ 4≤m ∧ Segment g k ∧ ¬ Segment g ((m-2)*k) := by
  obtain ⟨K,hK,h0,φ,hφ⟩ := hz.fiber
  have q : Collision g φ z :=
    ⟨hφ,g.not_constant φ hz.prime.not_isUnit (fun b => (hφ.zero_iff b).mp),x,hx,y,hy,hn,
      by rw [← sub_eq_zero,← map_sub,hφ.zero_iff];exact hd⟩
  obtain ⟨n,j,w⟩ := q.initial_layer
  exact ⟨q.common_factor,q.unique_pair,w.four,w.start_segment,w.endpoint⟩

end StanleyM3.Shared
