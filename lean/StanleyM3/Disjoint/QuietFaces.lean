module
public import StanleyM3.Disjoint.GammaList

/-! In the absence of a new segment, the two directions at minimal
and nonminimal old contacts differ by one. The pole test separates all
residues and the unscaled orders give one common contact for the pairs. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 HighCol
variable {a m s c k i w : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

namespace Record
variable (r : Record q)

def label₀ (x : RTree) : K[X] := X^r.geo * C (emb (r.γ x))
def probe (z : RTree) : K[X] := X - C (emb ((r.corrected r.geo z).coeff 0 - 1))
abbrev screen (z : RTree) := r.out r.geo (r.probe z) 1

theorem label₀_iff (x y : RTree) : r.label₀ x = r.label₀ y ↔ r.γ x = r.γ y := by
  rw [label₀,label₀,mul_right_inj' (pow_ne_zero _ X_ne_zero),C_injective.eq_iff,emb_inj.eq_iff]

theorem label₀_first (x y : RTree) :
    Lead (r.label₀ y-r.label₀ x) r.geo (emb (r.γ y-r.γ x)) := by
  rw [label₀,label₀,← mul_sub,← map_sub,← map_sub]
  exact ⟨dvd_mul_right _ _,by rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_C_zero]⟩

theorem label₀_varies : ¬Common (l+h) r.label₀ :=
  fun h => r.geo_change fun x hx y hy => (r.label₀_iff _ _).mp (h x hx y hy)

end Record

theorem quiet_face (tr : Trail q strong r) (hs : r.Quiet r.geo)
    (hb : LocalBudget a r.b r.geo) (hz : z ∈ l+h) (ht : Touch r x y i) :
    Face (r.screen z) (r.dataAt r.geo y-r.dataAt r.geo x) (r.label₀ y-r.label₀ x) := by
  have hc := r.corrected_common tr hs le_rfl hb.inner
  have hxy := hc y ht.right x ht.left
  have he := ht.data_head tr hb r.positive le_rfl hxy (r.probe z) 1
  have ho := (ht.data_order tr hb r.positive le_rfl hxy).1
  have hu : r.screen z (r.dataAt r.geo y-r.dataAt r.geo x).trailingCoeff =
      (X + if i=r.geo then 0 else 1) * C (emb ((r.slope y-r.slope x).coeff i)) := by
    rw [trailingCoeff,ho,Record.screen,he,hc x ht.left z hz,Record.probe]
    simp only [true_and,map_sub,map_one,one_mul]
    split <;> simp only [map_zero,map_one] <;> ring
  constructor
  · intro hh
    have hg := (ht.gamma_eq tr).mp ((r.label₀_iff ..).mp (sub_eq_zero.mp hh))
    rw [hu,ite_eq_right hg.ne',Obstruction.mul_0,coeff_add,coeff_X_zero,coeff_one,
      ite_eq_left rfl,zero_add,one_mul,coeff_C_zero]
    exact emb_ne ht.hit
  intro hn
  have hg : r.γ y ≠ r.γ x := mt (r.label₀_iff y x).mpr (sub_ne_zero.mp hn)
  have hi := ht.low.eq_of_not_lt (mt (ht.gamma_eq tr).mpr hg)
  have hq := r.label₀_first x y
  have hd := hq.order (emb_ne (sub_ne_zero.mpr hg))
  refine ⟨by rw [hd]; exact r.positive,by rw [ho,hd,hi],?_⟩
  rw [hu,ite_eq_left hi.symm,add_zero,trailingCoeff,hd,hq.coeff,ht.gamma_head tr hi.symm]
  simpa using (Lead.zero (C (emb ((r.slope y-r.slope x).coeff i)))).shift

theorem quiet_rows (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    ∃ w, Rows (r.dataAt r.geo) l h w ∧ Rows (r.dataAt r.geo) h l w := by
  have hb := local_budget tr hd r.positive le_rfl
  apply cross_rows q.toPair
  intro x hx y hy
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  have he := r.corrected_common tr hs le_rfl hb.inner y ht.right x ht.left
  have ho := ht.data_order tr hb r.positive le_rfl he
  exact ⟨ho.2,ht.pos.trans_eq ho.1.symm⟩

theorem gamma_distinct (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    (l.map r.γ).Nodup := by
  have hb := local_budget tr hd r.positive le_rfl
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  have hh : r.γ x ∈ h.map r.γ := by rw [← gamma_list tr hd hs]; exact Multiset.mem_map_of_mem _ hx
  obtain ⟨y,hy,hy'⟩ := Multiset.mem_map.mp hh
  have hf : Faces (r.screen x) (r.dataAt r.geo) r.label₀ l h := by
    intro z hz t ht
    obtain ⟨_,h₁⟩ := cross_contact tr hd hz ht
    exact quiet_face tr hs hb hx' h₁
  obtain ⟨w,hr,hr'⟩ := quiet_rows tr hd hs
  have hm := hf.matching hr hr' hx hy ((r.label₀_iff ..).mpr hy'.symm) r.label₀_varies
  exact (transfer_match (fun x _ y _ => r.label₀_iff x y) hm.1 hm.2).2


theorem cross_order {f : RTree → R[X]}
    (hh : ∀ y ∈ h, f y-f x ≠ 0 ∧ (f y-f x).natTrailingDegree = i) :
    (cross f h x).natTrailingDegree = h.card*i ∧ cross f h x ≠ 0 := by
  induction h using Multiset.induction_on with
  | empty => simp [cross]
  | @cons y h ih =>
    obtain ⟨ho,hn⟩ := ih (fun _ hh' => hh _ (Multiset.mem_cons_of_mem hh'))
    obtain ⟨hy,ht⟩ := hh _ (Multiset.mem_cons_self ..)
    rw [cross_cons,natTrailingDegree_mul hy hn,ht,ho,Multiset.card_cons,Nat.succ_mul,add_comm]
    exact ⟨rfl,mul_ne_zero hy hn⟩

theorem quiet_order (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hr : Rows (r.dataAt r.geo) l h w) (hx : x ∈ l) (hy : y ∈ h)
    (he : r.γ y = r.γ x) : Touch r x y (w-(m-1)*r.geo) := by
  have hb := local_budget tr hd r.positive le_rfl
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  have hD {z j} (ht : Touch r x z j) := ht.data_order tr hb r.positive le_rfl
    (r.corrected_common tr hs le_rfl hb.inner _ ht.right _ ht.left)
  obtain ⟨t,h₁⟩ := Multiset.exists_cons_of_mem hy
  have hn := gamma_distinct tr hd hs
  rw [gamma_list tr hd hs] at hn
  simp only [h₁,Multiset.map_cons,Multiset.nodup_cons] at hn
  have hc (z) (hz : z ∈ t) :
      r.dataAt r.geo z - r.dataAt r.geo x ≠ 0 ∧
      (r.dataAt r.geo z - r.dataAt r.geo x).natTrailingDegree = r.geo := by
    obtain ⟨j,hj⟩ := cross_contact tr hd hx (show z ∈ h by rw [h₁];exact Multiset.mem_cons_of_mem hz)
    have hv : r.γ z ≠ r.γ x := fun h => hn.1 (Multiset.mem_map.mpr ⟨z,hz,h.trans he.symm⟩)
    exact ⟨(hD hj).2,(hD hj).1.trans (hj.low.eq_of_not_lt (mt (hj.gamma_eq tr).mpr hv)).symm⟩
  obtain ⟨hu,hu'⟩ := cross_order (f := r.dataAt r.geo) (x := x) hc
  have hw := hr.order _ hx
  simp only [h₁,cross_cons] at hw
  rw [natTrailingDegree_mul (hD ht).2 hu',(hD ht).1,hu] at hw
  have hm := congrArg Multiset.card h₁
  rw [q.lenR,Multiset.card_cons] at hm
  rw [show m-1=t.card by omega,← hw,Nat.add_sub_cancel]
  exact ht


end StanleyM3.Disjoint
