module
public import StanleyM3.Three.Residue

/-! In a nonconstant two-sided triple, one row differs from at least
two opposite rows. If the types match, either side can be used. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {f : RTree → ℚ[X]}

def TwoOther (l h : Multiset RTree) (f : RTree → ℚ[X]) : Prop :=
  ∃ x ∈ l, ∃ y₁ y₂ y₃, h = y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0 ∧ f x ≠ f y₁ ∧ f x ≠ f y₂

theorem triple_list (hh : h.card = 3) : ∃ b c d, h = b ::ₘ c ::ₘ d ::ₘ 0 := by
  obtain ⟨b,hb⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < h.card by omega)
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hb
  rw [ht,Multiset.card_cons] at hh
  obtain ⟨c,d,hd⟩ := Multiset.card_eq_two.mp (show t.card = 2 by omega)
  exact ⟨b,c,d,by rw [ht,hd];rfl⟩

theorem no_two (hn : ¬TwoOther l h f) (hx : x ∈ l)
    {b c d : RTree} (ht : h = b ::ₘ c ::ₘ d ::ₘ 0) :
    (f x = f b ∨ f x = f c) ∧ (f x = f b ∨ f x = f d) ∧ (f x = f c ∨ f x = f d) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hv; exact hn ⟨x,hx,b,c,d,ht,hv⟩
  · by_contra! hv; exact hn ⟨x,hx,b,d,c,by rw [ht,Multiset.cons_swap d c],hv⟩
  by_contra! hv
  exact hn ⟨x,hx,c,d,b,by rw [ht,Multiset.cons_swap b c,Multiset.cons_swap b d],hv⟩

theorem no_two_common (hn : ¬TwoOther l h f) (hh : h.card = 3) : Common l f := by
  obtain ⟨b,c,d,ht⟩ := triple_list hh
  intro x hx y hy
  have := no_two hn hx ht
  have := no_two hn hy ht
  grind

theorem two_other (hl : l.card = 3) (hh : h.card = 3) (hv : ¬Common (l+h) f) :
    TwoOther l h f ∨ TwoOther h l f := by
  by_contra! hn
  obtain ⟨b,c,d,ht⟩ := triple_list hh
  have hb : b ∈ h := by simp [ht]
  have hc := no_two_common hn.2 hl
  have he (x) (hx : x ∈ l+h) : f x = f b := by
    rcases Multiset.mem_add.mp hx with hx|hx
    · rcases (no_two hn.1 hx ht).1 with he|he
      · exact he
      exact he.trans (hc _ (by simp [ht]) _ hb)
    exact hc _ hx _ hb
  exact hv fun x hx y hy => (he x hx).trans (he y hy).symm

theorem Frame.choose_matched (H : Frame P e r z) (C : Change P e σ)
    (he : l.map (P.new e) = h.map (P.new e)) : TwoOther l h (newHead P e σ) := by
  by_contra hn
  have hl := no_two_common hn q.lenR
  have hr (y) (hy : y ∈ l+h) : ∃ x ∈ l, newHead P e σ y = newHead P e σ x := by
    rcases Multiset.mem_add.mp hy with hy|hy
    · exact ⟨y,hy,rfl⟩
    obtain ⟨x,hx,he⟩ := Multiset.mem_map.mp
      (show P.new e y ∈ l.map (P.new e) by rw [he];exact Multiset.mem_map_of_mem _ hy)
    exact ⟨x,hx,by rw [newHead,newHead,H.same_type (by simp [hx]) (by simp [hy]) he.symm]⟩
  apply C.varies
  intro x hx y hy
  obtain ⟨b,hb,hh⟩ := hr x hx
  obtain ⟨d,hd,hg⟩ := hr y hy
  exact hh.trans ((hl _ hb _ hd).trans hg.symm)

end StanleyM3.Three

