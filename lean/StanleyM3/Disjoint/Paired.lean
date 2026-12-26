module
public import StanleyM3.Disjoint.Gain

/-! Data of the possible pairing at a new variation. All contacts
and all intermediate columns are measured in the original cost. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}

theorem Index.left_all {α : Type} {g : RTree → α}
    (ix : Index g l h X₀ Y₀) (i : Fin m) : X₀ i ∈ l+h := Multiset.mem_add.mpr (.inl (ix.mem_left i))
theorem Index.right_all {α : Type} {g : RTree → α}
    (ix : Index g l h X₀ Y₀) (i : Fin m) : Y₀ i ∈ l+h := Multiset.mem_add.mpr (.inr (ix.mem_right i))

def band (a b e : ℕ) : Finset ℕ := (range (e+1)).image (fun i => a-(b+i))

theorem mem_band (hi : i ≤ e) : a-(b+i) ∈ band a b e :=
  mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

theorem exclusive_band (hh : 2*(b+e) < a) : Exclusive a (band a b e) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := mem_range.mp hj
  omega

abbrev Record.markBand (r : Record q) (e : ℕ) := band a r.b e

structure Duo (r : Record q) (e w : ℕ) (X₀ Y₀ : Fin m → RTree) (p₀ : Fin m → ℕ) : Prop
    extends Index (r.new e) l h X₀ Y₀ where
  next : r.Next e
  trail : Trail q false r
  apart : r.disjoint
  half : 2*(r.b+e) < a
  touch : ∀ i, Touch r (X₀ i) (Y₀ i) (p₀ i)
  order : ∀ i, w = p₀ i + sumDepth (r.label e) h (X₀ i)
  choice : (e=r.geo ∧ ∀ i, p₀ i=r.geo) ∨
    (e=r.geo → ∀ i, r.γ (Y₀ i) = r.γ (X₀ i))

theorem paired (n : r.Next e) (tr : Trail q false r) (hd : r.disjoint)
    (hh : 2*(r.b+e) < a) (he : l.map (r.new e) = h.map (r.new e)) (hn : (l.map (r.new e)).Nodup) :
    ∃ X₀ Y₀ p₀ w, Duo r e w X₀ Y₀ p₀ := by
  obtain ⟨x,y,ix⟩ := indexing q.lenL he hn
  choose p hp using fun i => cross_contact tr hd (ix.mem_left i) (ix.mem_right i)
  obtain ⟨w,hw,hc⟩ := n.alphaorder tr hd (he ▸ hn)
  refine ⟨x,y,p,w,ix,n,tr,hd,hh,hp,
    fun i => hw _ (ix.mem_left i) _ (ix.mem_right i) (ix.paired i) _ (hp i),?_⟩
  rcases hc with ⟨h₀,hc⟩|hc
  · exact .inl ⟨h₀,fun i => hc _ (ix.mem_left i) _ (ix.mem_right i) (ix.paired i) _ (hp i)⟩
  exact .inr fun h₀ i => hc h₀ _ (ix.mem_left i) _ (ix.mem_right i) (ix.paired i)

def names (r : Record q) (e : ℕ) (X₀ : Fin m → RTree) (i : Fin m) := r.corrected e (X₀ i)

theorem listed_sum {M : Type} [AddCommMonoid M] (he : univ.val.map X₀ = l) (f : RTree → M) :
    (l.map f).sum = ∑ i, f (X₀ i) := by
  rw [← he,Multiset.map_map]; rfl

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem cost : LocalBudget a r.b e := local_budget g.trail g.apart g.next.pos g.next.bounded

theorem rightName (i : Fin m) : r.corrected e (Y₀ i) = r.corrected e (X₀ i) :=
  curve_inj ((g.next.label_iff g.trail g.cost.outer (g.left_all i) (g.right_all i)).mpr (g.paired i))

theorem injective : Function.Injective (names r e X₀) := by
  intro i j he
  exact g.unique ((g.next.label_iff g.trail g.cost.outer (g.left_all j) (g.left_all i)).mp
    (congrArg curve he))

theorem short (i j : Fin m) (hne : i ≠ j) :
    0 < reach (names r e X₀) i j ∧ reach (names r e X₀) i j + 2 ≤ e := by
  have hd := g.injective.ne hne
  obtain ⟨t,ht,he,hd',hv⟩ := g.next.contact_pos g.trail g.cost.outer (g.left_all j)
    (g.left_all i) (fun h => hd (curve_inj h))
  rw [reach,names,names,order_at hd' hv]
  omega

theorem bound (i j : Fin m) : reach (names r e X₀) i j < e := by
  by_cases he : i = j
  · subst j; simpa [reach] using g.next.pos
  have := (g.short i j he).2
  omega

theorem total (i : Fin m) : w = p₀ i + ∑ j, reach (names r e X₀) i j := by
  rw [g.order i,sumDepth,listed_sum g.right]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [depth_comm,depth,Record.label,Record.label,g.rightName,← curve_sub,curve_order]
  rfl

end Duo
end StanleyM3.Disjoint
