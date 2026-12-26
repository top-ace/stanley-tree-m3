module
public import StanleyM3.Disjoint.Change

/-! Every equal new type contributes the old contact order. Evaluating
the old variable at zero detects simultaneously on all rows whether
the correction in the later slope drops the new variable. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (Rows cross)
variable {a m i j s c k w e : ℕ} {l h u v t : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

def sumDepth (g : RTree → K[X]) (h : Multiset RTree) (x : RTree) :=
  (h.map fun y => depth (g x) (g y)).sum

theorem count_order {f : RTree → R[X]} {g : RTree → K[X]}
    (hh : ∀ y ∈ h, f y-f x ≠ 0 ∧ (f y-f x).natTrailingDegree = depth (g x) (g y)) :
    (cross f h x).natTrailingDegree = sumDepth g h x ∧ cross f h x ≠ 0 := by
  induction h using Multiset.induction_on with
  | empty => simp [cross,sumDepth]
  | @cons y h ih =>
    obtain ⟨he,hn⟩ := ih (fun _ h => hh _ (Multiset.mem_cons_of_mem h))
    obtain ⟨hy,ht⟩ := hh y (Multiset.mem_cons_self ..)
    rw [HighCol.cross_cons,natTrailingDegree_mul hy hn,ht,he,sumDepth,sumDepth,
      Multiset.map_cons,Multiset.sum_cons]
    exact ⟨rfl,mul_ne_zero hy hn⟩

theorem cross_ne_proj {f : RTree → R[X]} {π : R →+* K[X]}
    (hh : ∀ y ∈ t, π (f y-f x).trailingCoeff ≠ 0) :
    π (cross f t x).trailingCoeff ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    simp [cross,trailingCoeff_eq_coeff_zero (show (1:R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    rw [HighCol.cross_cons,trailingCoeff_mul,map_mul]
    exact mul_ne_zero (hh y (Multiset.mem_cons_self ..))
      (ih fun _ h => hh _ (Multiset.mem_cons_of_mem h))

namespace Record.Next
variable (n : r.Next e)
include n

theorem off_ne (tr : Trail q strong r) (hd : r.disjoint)
    (hx : x ∈ l) (hy : y ∈ h) (hne : r.new e y ≠ r.new e x) :
    (r.dataAt e y-r.dataAt e x).natTrailingDegree = depth (r.label e x) (r.label e y) ∧
      r.dataAt e y-r.dataAt e x ≠ 0 ∧
      r.out e 0 X (r.dataAt e y-r.dataAt e x).trailingCoeff ≠ 0 := by
  have hb := local_budget tr hd n.pos n.bounded
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  have hn : r.label e y ≠ r.label e x := mt (n.label_iff tr hb.outer hx' hy').mp hne
  have hh := n.project_off_order 0 tr hb hx' hy' hn
  have he := (hh.other (sub_ne_zero.mpr hn)).2
  refine ⟨he.1,(hh.positive (sub_ne_zero.mpr hn)).1,fun hz => ?_⟩
  have ha := he.2.coeff
  rw [hz,coeff_zero] at ha
  exact (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr hn)) ha.symm

theorem on_zero (tr : Trail q strong r) (hd : r.disjoint)
    (ht : Touch r x y i) (hh : r.new e y = r.new e x) :
    r.out e 0 X (r.dataAt e y-r.dataAt e x).trailingCoeff = 0 ↔ e=r.geo ∧ i=r.geo := by
  have hb := local_budget tr hd n.pos n.bounded
  have he := (n.label_iff tr hb.outer ht.left ht.right).mpr hh
  have ha := ht.data_order tr hb n.pos n.bounded (curve_inj he)
  rw [trailingCoeff,ha.1,ht.data_head tr hb n.pos n.bounded (curve_inj he),
    n.corrected_zero hb.outer ht.left]
  split
  · simp_all only [sub_self,map_zero,mul_zero,zero_add,zero_mul,true_and]
  rename_i hf
  rw [sub_zero,map_one,map_one,mul_one,zero_add]
  exact iff_of_false (mul_ne_zero X_ne_zero (C_ne_zero.mpr (emb_ne ht.hit))) hf

theorem row_order (tr : Trail q strong r) (hd : r.disjoint)
    (hn : (h.map (r.new e)).Nodup) (hr : Rows (r.dataAt e) l h w)
    (hx : x ∈ l) (hy : y ∈ h) (he : r.new e y = r.new e x) (ht : Touch r x y i) :
    w = i + sumDepth (r.label e) h x ∧
    (r.out e 0 X (cross (r.dataAt e) h x).trailingCoeff = 0 ↔ e=r.geo ∧ i=r.geo) := by
  obtain ⟨t,hs⟩ := Multiset.exists_cons_of_mem hy
  have hb := local_budget tr hd n.pos n.bounded
  have hv := (n.label_iff tr hb.outer ht.left ht.right).mpr he
  have ha := ht.data_order tr hb n.pos n.bounded (curve_inj hv)
  simp only [hs,Multiset.map_cons,Multiset.nodup_cons] at hn
  have hu (z) (hz : z ∈ t) := n.off_ne tr hd hx
    (show z ∈ h from hs.symm ▸ Multiset.mem_cons_of_mem hz)
    (fun hh => hn.1 (Multiset.mem_map.mpr ⟨z,hz,hh.trans he.symm⟩))
  obtain ⟨ho,hc⟩ := count_order (h := t) (f := r.dataAt e) (x := x) (g := r.label e) (fun z hz => ⟨(hu z hz).2.1,(hu z hz).1⟩)
  have hp := cross_ne_proj (t := t) (x := x) (π := r.out e 0 X) (f := r.dataAt e) (fun z hz => (hu z hz).2.2)
  constructor
  · rw [← hr.order x hx]
    simp only [hs,HighCol.cross_cons,natTrailingDegree_mul ha.2 hc,ha.1,ho,
      sumDepth,Multiset.map_cons,Multiset.sum_cons,hv,same_depth,zero_add]
  simp only [hs,HighCol.cross_cons,trailingCoeff_mul,map_mul,mul_eq_zero,or_iff_left hp]
  exact n.on_zero tr hd ht he

end Record.Next

theorem Record.Next.alphaorder (n : r.Next e) (tr : Trail q strong r) (hd : r.disjoint)
    (hn : (h.map (r.new e)).Nodup) :
    ∃ w, (∀ x ∈ l, ∀ y ∈ h, r.new e y = r.new e x →
      ∀ i, Touch r x y i → w = i + sumDepth (r.label e) h x) ∧
    ((e = r.geo ∧ ∀ x ∈ l, ∀ y ∈ h, r.new e y = r.new e x →
      ∀ i, Touch r x y i → i = r.geo) ∨
    (e = r.geo → ∀ x ∈ l, ∀ y ∈ h, r.new e y = r.new e x → r.γ y = r.γ x)) := by
  obtain ⟨w,hL,_⟩ := n.rows tr hd
  refine ⟨w,fun x hx y hy he i ht => (n.row_order tr hd hn hL hx hy he ht).1,?_⟩
  obtain ⟨z,hz⟩ := q.exists_left
  by_cases he : e = r.geo ∧ r.out e 0 X (cross (r.dataAt e) h z).trailingCoeff = 0
  · left
    refine ⟨he.1,fun x hx y hy hxy i ht => ?_⟩
    exact (((n.row_order tr hd hn hL hx hy hxy ht).2).mp (by
      rw [hL.common _ hx _ hz]; exact he.2)).2
  right
  intro h₀ x hx y hy hxy
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  apply (ht.gamma_eq tr).mpr
  refine ht.low.lt_of_ne fun hi => he ⟨h₀,?_⟩
  rw [hL.common _ hz _ hx]
  exact (n.row_order tr hd hn hL hx hy hxy ht).2.mpr ⟨h₀,hi.symm⟩


end StanleyM3.Disjoint
