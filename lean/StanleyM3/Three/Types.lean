module
public import StanleyM3.Three.ChargeRows

/-! Among three rows a nontrivial common multiplicity has to be one. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem uniform_multiset {S : Type} [DecidableEq S] {A B : Multiset S}
    (hl : ∀ z ∈ A, B.count z = d) (hr : ∀ z ∈ B, A.count z = d) (hd : 0 < d) :
    A = B := by
  apply Multiset.ext.mpr
  intro z
  by_cases hz : z ∈ A
  · have hh : z ∈ B := Multiset.count_pos.mp (hd.trans_eq (hl z hz).symm)
    exact (hr _ hh).trans (hl _ hz).symm
  have hn : z ∉ B := fun h => hz (Multiset.count_pos.mp (hd.trans_eq (hr z h).symm))
  rw [Multiset.count_eq_zero_of_notMem hz,Multiset.count_eq_zero_of_notMem hn]

theorem uniform_three {S : Type} [DecidableEq S] {A : Multiset S}
    (ht : A.card = 3) (ha : ∀ z ∈ A, A.count z = d) : d = 1 ∨ d = 3 := by
  have he := Multiset.sum_count_eq_card (m := A) (s := A.toFinset)
    (fun z hz => Multiset.mem_toFinset.mpr hz)
  rw [Finset.sum_congr rfl (g := fun _ => d) (fun z hz => ha _ (Multiset.mem_toFinset.mp hz)),
    Finset.sum_const,smul_eq_mul,ht,mul_comm] at he
  exact (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ ⟨_,he.symm⟩

theorem classify (tr : Trail q true p) (hb : k < p.b) : p.disjoint ∨ p.matched := by
  obtain ⟨d,hl,hr⟩ := equal_count tr hb
  have hl' (z) (hz : z ∈ l.map p.seg) : (h.map p.seg).count z = d := by
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact hl _ hx
  have hr' (z) (hz : z ∈ h.map p.seg) : (l.map p.seg).count z = d := by
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact hr _ hx
  by_cases he : d = 0
  · left
    intro x hx y hy hh
    exact (Multiset.count_eq_zero.mp ((hl x hx).trans he)) (Multiset.mem_map.mpr
      ⟨y,hy,hh.symm⟩)
  have hm := uniform_multiset hl' hr' (Nat.pos_of_ne_zero he)
  rw [← hm] at hr'
  have hc : (l.map p.seg).card = 3 := by rw [Multiset.card_map,q.lenL]
  rcases uniform_three hc hr' with h₁|h₃
  · exact .inr ⟨hm,Multiset.nodup_iff_count_eq_one.mpr fun z hz => (hr' z hz).trans h₁⟩
  exfalso
  apply p.vary
  have hv (z) (hz : z ∈ l+h) : p.seg z ∈ l.map p.seg := by
    rcases Multiset.mem_add.mp hz with e|e
    · exact Multiset.mem_map_of_mem _ e
    rw [hm];exact Multiset.mem_map_of_mem _ e
  intro x hx y hy
  exact Multiset.count_eq_card.mp ((hr' _ (hv _ hx)).trans (h₃.trans hc.symm)) _ (hv _ hy)

end StanleyM3.Three

