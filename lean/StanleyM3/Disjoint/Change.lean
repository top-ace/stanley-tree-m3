module
public import StanleyM3.Disjoint.Contact

/-! Off-label contacts of a new segment. The first derivative in the
new direction determines the linear coefficient of every projected
factor, even in the presence of the quadratic term. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
variable {a m i j s c k w e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

def Record.label (r : Record q) (e : ℕ) (x : RTree) := curve (r.corrected e x)

namespace Record.Next
variable (n : r.Next e)
include n

theorem contact_range (tr : Trail q strong r) (hb : 2*r.b+e<a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hd : r.new e y ≠ r.new e x) :
    ¬Close (e-1) (r.corrected e y) (r.corrected e x) := by
  intro he
  have h₁ : (r.new e y).order = e := (n.actual (by omega) hy).upper_order n.pos
  have h₂ : (r.new e x).order = e := (n.actual (by omega) hx).upper_order n.pos
  apply hd
  apply geometric_prefix (h₁.trans h₂.symm)
  intro j hj
  rw [h₁] at hj
  rw [← geom_coeff,map_sub,← n.corrected_difference tr hb hy hx]
  exact X_pow_dvd_iff.mp he j hj

theorem label_iff (tr : Trail q strong r) (hb : 2*r.b+e<a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.label e y = r.label e x ↔ r.new e y = r.new e x := by
  constructor
  · intro he
    by_contra hh
    apply n.contact_range tr hb hx hy hh
    rw [show r.corrected e y = r.corrected e x from curve_inj he]
    exact Close.refl ..
  intro he
  apply curve_inj.eq_iff.mpr
  rw [← sub_eq_zero,n.corrected_difference tr hb hy hx,he,sub_self]

theorem label_varies (tr : Trail q strong r) (hb : 2*r.b+e<a) :
    ¬Common (l+h) (r.label e) := by
  intro he
  apply n.vary
  intro x hx y hy
  exact code_eq_iff.mpr ⟨iff_of_true (n.actual (by omega) hx) (n.actual (by omega) hy),
    fun _ => (n.label_iff tr hb hy hx).mp (he _ hx _ hy)⟩

theorem contact_pos (tr : Trail q strong r) (hb : 2*r.b+e<a)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hd : r.label e y ≠ r.label e x) :
    ∃ i, 0 < i ∧ i < e-1 ∧ Close i (r.corrected e y) (r.corrected e x) ∧
      (r.corrected e y - r.corrected e x).coeff i ≠ 0 := by
  have hh := n.contact_range tr hb hx hy (mt (n.label_iff tr hb hx hy).mpr hd)
  unfold Close at hh
  rw [X_pow_dvd_iff] at hh
  push Not at hh
  let i := Nat.find hh
  obtain ⟨hi,hn⟩ := Nat.find_spec hh
  change i < e-1 at hi
  refine ⟨i,Nat.pos_of_ne_zero (fun h => hn ?_),hi,?_,hn⟩
  · rw [show Nat.find hh = 0 from h,coeff_sub,n.corrected_zero hb hy,n.corrected_zero hb hx,sub_self]
  exact X_pow_dvd_iff.mpr fun j hj => not_not.mp (fun hv => Nat.find_min hh hj ⟨by omega,hv⟩)

end Record.Next

theorem corr_local (r : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e)
    (hc : Close i (r.corrected e y) (r.corrected e x)) :
    Close i (deriv (a-(r.b+e)) (Path.lower y r.b)) (deriv (a-(r.b+e)) (Path.lower x r.b)) := by
  have hd (z) : X^i ∣ r.defect e z := by
    rw [Record.defect]
    split
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
    exact dvd_zero _
  rw [local_deriv r hx,local_deriv r hy]
  have he := hc.sub (Close.of_dvd (hd y) (hd x))
  rwa [Record.corrected,Record.corrected,add_sub_cancel_right,add_sub_cancel_right] at he

theorem corr_quad (tr : Trail q strong r) (hb : LocalBudget a r.b e) (he : e ≤ r.geo)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ e)
    (hc : Close i (r.corrected e y) (r.corrected e x)) :
    Close i (r.quad e y) (r.quad e x) := by
  have := hb.inner
  have := hb.outer
  have hh := corr_local r hx hy hi hc
  exact twohigh_order tr hy hx (by omega) (by omega) (by omega) (by omega)
    (by omega) (hi.trans he) hh hh

theorem B_difference (tr : Trail q strong r) (hb : LocalBudget a r.b e) (he : e ≤ r.geo)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close e (r.B e y - r.B e x) (r.L x * (r.corrected e y - r.corrected e x)) := by
  have ht (z) (hz : z ∈ l+h) : Close e (r.B e z) (r.L x * r.corrected e z) := by
    have hg : Close e (r.L z) (r.L x) := (r.current tr.prior hz hx).product.mono he
    have hv : X^e ∣ r.defect e z := by
      rw [Record.defect]; split
      · exact dvd_mul_left _ _
      exact dvd_zero _
    have hh : Close e (r.corrected e z-r.defect e z) (r.corrected e z) := by
      rw [Close,sub_right_comm,sub_self,zero_sub,dvd_neg]; exact hv
    exact ((r.corrected_transfer hz hb.outer).mono (Nat.le_add_left _ _)).trans (hg.mul hh)
  rw [mul_sub]
  exact (ht _ hy).sub (ht _ hx)


theorem order_at {F : Series} (hf : X^i ∣ F) (hn : F.coeff i ≠ 0) :
    F.natTrailingDegree = i := by
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hn)
  have he : F ≠ 0 := by intro he; rw [he,coeff_zero] at hn; contradiction
  exact le_of_not_gt fun hh => trailingCoeff_ne_zero.mpr he (X_pow_dvd_iff.mp hf _ hh)

theorem lead_linear (v : K) (P Q : K[X]) :
    Lead (X*C v + P*X^2*Q) 1 v := by
  have hd : X^2 ∣ P*X^2*Q := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : Lead (X*C v) 1 v := by simpa using (Lead.zero (C v)).shift
  exact ⟨dvd_add he.dvd (mono_dvd hd (by decide)),by
    rw [coeff_add,he.coeff,X_pow_dvd_iff.mp hd _ (by decide : 1 < 2),add_zero]⟩

namespace Record.Next
variable (n : r.Next e)
include n

theorem project_off_order (Z : K[X]) (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hne : r.label e y ≠ r.label e x) :
    Face (r.out e Z X) (r.dataAt e y-r.dataAt e x) (r.label e y-r.label e x) := by
  obtain ⟨i,hi,hie,hc,hn⟩ := n.contact_pos tr hb.outer hx hy hne
  have h₁ : i < r.geo := by have := n.bounded; omega
  have h₂ := B_difference tr hb n.bounded hx hy
  have h₃ : Close i (r.B e y) (r.B e x) :=
    (h₂.mono (by omega : i ≤ e)).dvd (dvd_mul_of_dvd_right hc _)
  have h₄ := Record.data_close hb n.pos hx hy (h₁.trans tr.geo_lt).le
    ((r.slope_agree tr hy hx).mono h₁.le) h₃ (corr_quad tr hb n.bounded hx hy (by omega) hc)
  have hv := Record.projected hb n.pos Z X hx hy (h₁.trans tr.geo_lt)
  rw [X_pow_dvd_iff.mp (r.slope_agree tr hy hx) _ h₁,map_zero emb,map_zero C,mul_zero,zero_add,
    h₂.coeff (by omega),left_edge _ _ hc,Record.L,path_zero,one_mul] at hv
  have he : Lead (r.out e Z X ((r.dataAt e y-r.dataAt e x).coeff i)) 1
      (emb ((r.corrected e y-r.corrected e x).coeff i)) := by
    rw [hv]
    exact lead_linear _ _ _
  obtain ⟨hd,ht,_⟩ := lead_projection (π := r.out e Z X) h₄ rfl
    (fun hh => emb_ne hn (by rw [← he.coeff,hh,coeff_zero]))
  have hq : (r.label e y-r.label e x).natTrailingDegree = i := by
    rw [Record.label,Record.label,← curve_sub,curve_order]
    exact order_at hc hn
  refine ⟨fun hz => (hne (sub_eq_zero.mp hz)).elim,fun _ => ⟨by omega,by omega,?_⟩⟩
  rw [ht,trailingCoeff,hq,Record.label,Record.label,← curve_sub,
    curve_coeff]
  exact he

theorem same_order (tr : Trail q strong r) (hb : LocalBudget a r.b e)
    (ht : Touch r x y i) (h : r.label e y = r.label e x) :
    Face (r.out e 1 X) (r.dataAt e y-r.dataAt e x) (r.label e y-r.label e x) := by
  have hs : r.corrected e y = r.corrected e x := curve_inj h
  have he := ht.data_head tr hb n.pos n.bounded hs 1 X
  obtain ⟨hd,_⟩ := ht.data_order tr hb n.pos n.bounded hs
  refine ⟨fun _ => ?_,fun hn => (hn (sub_eq_zero.mpr h)).elim⟩
  rw [trailingCoeff,hd,he,Obstruction.mul_0,coeff_C_zero,coeff_add,coeff_X_mul_zero,
    add_zero,coeff_one,ite_eq_left rfl,one_mul]
  exact emb_ne ht.hit

theorem faces (tr : Trail q strong r) (hd : r.disjoint) :
    Faces (r.out e 1 X) (r.dataAt e) (r.label e) l h := by
  have hb := local_budget tr hd n.pos n.bounded
  intro x hx y hy
  by_cases he : r.label e y = r.label e x
  · obtain ⟨_,ht⟩ := cross_contact tr hd hx hy
    exact n.same_order tr hb ht he
  exact n.project_off_order 1 tr hb (by simp [hx]) (by simp [hy]) he

theorem rows (tr : Trail q strong r) (hd : r.disjoint) :
    ∃ w, HighCol.Rows (r.dataAt e) l h w ∧ HighCol.Rows (r.dataAt e) h l w := by
  have hb := local_budget tr hd n.pos n.bounded
  apply cross_rows q.toPair
  intro x hx y hy
  by_cases he : r.label e y = r.label e x
  · obtain ⟨_,ht⟩ := cross_contact tr hd hx hy
    obtain ⟨ho,hn⟩ := ht.data_order tr hb n.pos n.bounded (curve_inj he)
    exact ⟨hn,ht.pos.trans_eq ho.symm⟩
  exact (n.faces tr hd _ hx _ hy).positive (sub_ne_zero.mpr he)

end Record.Next



theorem transfer_match {α β : Type} {f : RTree → α} {g : RTree → β}
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, f x = f y ↔ g x = g y)
    (he : l.map f = h.map f) (hn : (l.map f).Nodup) :
    l.map g = h.map g ∧ (l.map g).Nodup := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    rw [Multiset.map_zero] at he
    have hp : h = 0 := Multiset.card_eq_zero.mp (by rw [← Multiset.card_map f,← he]; simp)
    simp [hp]
  | @cons x l ih =>
    have hh : f x ∈ h.map f := by rw [← he]; simp
    obtain ⟨y,hy,hxy⟩ := Multiset.mem_map.mp hh
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hy
    have h' : g y = g x := (hc _ (by simp) _ (by simp)).mp hxy
    rw [Multiset.map_cons,Multiset.map_cons,hxy,Multiset.cons_inj_right] at he
    rw [Multiset.map_cons,Multiset.nodup_cons] at hn
    have hs (z) (hz : z ∈ l+t) : z ∈ x ::ₘ l + (y ::ₘ t) := by
      rcases Multiset.mem_add.mp hz with h|h <;> simp [h]
    obtain ⟨he',hn'⟩ := ih (fun _ hz _ hv => hc _ (hs _ hz) _ (hs _ hv)) he hn.2
    rw [Multiset.map_cons,Multiset.map_cons,h',Multiset.nodup_cons]
    refine ⟨by rw [he'],?_,hn'⟩
    intro hh
    obtain ⟨z,hz,hzx⟩ := Multiset.mem_map.mp hh
    exact hn.1 (Multiset.mem_map.mpr ⟨z,hz,(hc _ (by simp [hz]) _ (by simp)).mpr hzx⟩)

/-- The multiplicity assertion of Lemma alphamatch, valid also when
the new mark can be repeated. -/
theorem Record.Next.alphamatch (n : r.Next e) (tr : Trail q strong r) (hd : r.disjoint)
    (hb : 2*r.b+e < a) :
    (∀ x ∈ l, ∀ y ∈ h, r.new e x ≠ r.new e y) ∨
    (l.map (r.new e) = h.map (r.new e) ∧ (l.map (r.new e)).Nodup) := by
  by_cases he : ∀ x ∈ l, ∀ y ∈ h, r.new e x ≠ r.new e y
  · exact .inl he
  push Not at he
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  obtain ⟨w,h₁,h₂⟩ := n.rows tr hd
  have hh := n.label_iff tr hb (show y ∈ l+h by simp [hy]) (show x ∈ l+h by simp [hx])
  have hm := (n.faces tr hd).matching h₁ h₂ hx hy (hh.mpr hxy) (n.label_varies tr hb)
  exact .inr (transfer_match (fun _ hu _ hv => n.label_iff tr hb hv hu) hm.1 hm.2)


end StanleyM3.Disjoint
