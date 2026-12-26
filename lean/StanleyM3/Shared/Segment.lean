module
public import StanleyM3.Shared.Return

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open StanleyM3.Path
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

structure Segment (g : Data a m s k l h u) (d : ℕ) : Prop where
  half : 2*d < a
  common : CommonUpper (l+h) d
  present : Present g.base d

theorem Initial.start_segment (w : Initial g φ z n j) : Segment g k :=
  ⟨g.short,g.upper,w.present⟩

namespace Segment
variable (w : Segment g d)
include w

theorem shared (hx : x ∈ l+h) : SameThrough g.base x d :=
  w.common.same (by simp [g.mem]) hx ((g.left _ g.mem).trans (g.maximal x hx).symm)

theorem actual (hx : x ∈ l+h) : Present x d :=
  ((w.shared hx).present d le_rfl).mp w.present

theorem size (hx : x ∈ l+h) : (lower x d).order = a-d := by
  have := (w.actual hx).add_order
  have := g.maximal x hx
  omega

theorem lift (hx : x ∈ l+h) : plug (route g.base d) (lower x d) = x := by
  rw [(w.shared hx).route_eq le_rfl (by rw [g.left _ g.mem];exact w.half.le)]
  exact (w.actual hx).spec.2

theorem down (ht : ∀ x ∈ v, x ∈ l+h) :
    ∃ t : Multiset RTree, v = t.map (plug (route g.base d)) ∧ ∀ x ∈ t, x.order = a-d := by
  refine ⟨v.map (fun x => lower x d),?_,?_⟩
  · rw [Multiset.map_map]
    exact (Multiset.map_id _).symm.trans
      (Multiset.map_congr rfl (fun x hx => (w.lift (ht x hx)).symm))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  exact w.size (ht y hy)

theorem equality {t t' : Multiset RTree} (ht : ∀ x ∈ t, x ∈ l+h) (ht' : ∀ x ∈ t', x ∈ l+h)
    (he : X^(a-d) ∣ (t.map (atom φ)).sum - (t'.map (atom φ)).sum) :
    (t.map (atom φ)).sum = (t'.map (atom φ)).sum := by
  obtain ⟨l₁,rfl,h₁⟩ := w.down ht
  obtain ⟨l₂,rfl,h₂⟩ := w.down ht'
  have hd := down_sum φ _ (by have := w.half; omega) h₁ h₂ he
  rw [atom_sum,atom_sum]
  apply read_sum _ (a:=a) (fun _ hx => g.maximal _ (ht _ hx)) (fun _ hx => g.maximal _ (ht' _ hx))
  rw [read_plug _ h₁,read_plug _ h₂,read_rebuild _ hd]

theorem distance (p : Collision g φ z) (hx : x ∈ l) (hy : y ∈ h) :
    ¬ X^(a-d) ∣ atom φ y-atom φ x := by
  intro he
  have e := w.equality (φ:=φ) (t:={y}) (t':={x})
    (fun _ h => by rw [Multiset.mem_singleton.mp h];simp [hy])
    (fun _ h => by rw [Multiset.mem_singleton.mp h];simp [hx]) (by simpa using he)
  simp only [Multiset.map_singleton,Multiset.sum_singleton] at e
  exact p.separate g hx hy (by rw [e,sub_self];exact dvd_zero _)

end Segment

end StanleyM3.Shared
