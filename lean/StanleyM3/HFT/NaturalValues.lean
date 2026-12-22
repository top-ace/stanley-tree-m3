module
public import StanleyM3.HFT.MiddleScale
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

theorem whole_val (hw : Place.Base (lower π (j-1)) w)
    (ho : z.order = j) (hz : (z.D.map π).IsRoot t) (ht : 1 < w t) :
    w t^j = w (π (p j)) := by
  have hm := (monic_A j z).map (coord π (j-1))
  have he := hw.large ht hm.ne_zero
  have e := whole_root ho hz
  unfold partA at e
  rw [e,w.map_neg,(monic_A j z).natDegree_map,deg_A,ho] at he
  exact he.symm

theorem whole_size (hw : Place.Base (lower π (j-1)) w)
    (ho : z.order = j) (hz : (z.D.map π).IsRoot t) (hu : 1 < w (π (p j))) :
    1 < w t ∧ w t^j = w (π (p j)) := by
  have ht : 1 < w t := by
    by_contra! hb
    have he := hw.small hb (partA π j z)
    rw [whole_root ho hz,w.map_neg] at he
    exact hu.not_ge he
  exact ⟨ht,whole_val hw ho hz ht⟩

theorem child_val (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hu : w (π (p j)) = w t^j) (ho : z.order ≤ j) :
    w ((z.D.map π).eval t) ≤ w t^z.order := by
  rcases ho.eq_or_lt with h|h
  · rw [remove_top h,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
      ← coord_back π (low_A j z),eval_map,← aeval_def]
    apply (w.map_add _ _).trans
    rw [hw.large ht ((monic_A j z).map _).ne_zero,(monic_A j z).natDegree_map,deg_A,h,hu,max_self]
  have hl : LowPoly j z.D := cut_tree (Nat.le_sub_one_of_lt h)
  rw [← coord_back π hl,eval_map,← aeval_def,hw.large ht (z.D_monic.map _).ne_zero,
    z.D_monic.natDegree_map,D_degree]

theorem natural_forest (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hu : w (π (p j)) = w t^j) (hs : ∀ y ∈ s, y.order ≤ j) :
    w (((s.map D).prod.map π).eval t) ≤ w t^total s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,map_mul,total_cons,pow_add]
    exact mul_le_mul (child_val hw ht hu (hs _ (Multiset.mem_cons_self ..)))
      (ih fun _ hy => hs _ (Multiset.mem_cons_of_mem hy)) zero_le zero_le

theorem whole_drop (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (ho : z.order = j) (he : y.order = j) (hz : (z.D.map π).IsRoot t) :
    w ((y.D.map π).eval t) < w t^y.order := by
  let F := partA π j y - partA π j z
  have hd : F.natDegree < j :=
    den_bound ((monic_A j y).map _) ((monic_A j z).map _)
      (by rw [partA,(monic_A j y).natDegree_map,deg_A,he])
      (by rw [partA,(monic_A j z).natDegree_map,deg_A,ho]) (ho ▸ z.order_pos)
  have hh : (y.D.map π).eval t = aeval t F := by
    rw [show F = partA π j y - partA π j z from rfl,map_sub,whole_root ho hz,sub_neg_eq_add,
      remove_top he,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,← coord_back π (low_A j y),
      eval_map,← aeval_def]
    rfl
  rw [hh,he]
  by_cases hf : F = 0
  · rw [hf,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans ht) _
  rw [hw.large ht hf]
  exact pow_lt_pow_right₀ ht hd


theorem core_bounded (hw : Place.Base (lower π (j-1)) w)
    (hs : Short j x) (ht : w t ≤ 1) (hu : w (π (p j)) ≤ 1) :
    w ((x.L.map π).eval t) ≤ 1 := by
  have he := width_core π hs (rfl : count j x.children = _)
  rw [eval_eq_sum_range]
  apply w.map_sum_le
  intro i _
  obtain ⟨f,_,hf⟩ := he i
  rw [← hf,map_mul,map_pow]
  exact (mul_le_of_le_one_left zero_le (hw.small hu f)).trans (pow_le_one₀ zero_le ht)

omit [CharZero E] in
theorem gamma_root (hx : (x.D.map π).IsRoot t) (w : Valuation E Γ) :
    w (π x.U) = w ((x.L.map π).eval t) := by
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at hx
  rw [eq_neg_of_add_eq_zero_right hx,w.map_neg]

theorem gamma_drop (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (hs : Short j x) (hy : y ∈ x.children) (he : y.order = j)
    (ho : z.order = j) (hz : (z.D.map π).IsRoot t) (hx : (x.D.map π).IsRoot t) :
    w (π x.U)^j < w (π (p j))^x.order := by
  obtain ⟨ht,hj⟩ := whole_size hw ho hz hu
  obtain ⟨s,h⟩ := Multiset.exists_cons_of_mem hy
  have h' : ∀ a ∈ s, a.order ≤ j := fun a ha => hs a (by rw [h]; exact Multiset.mem_cons_of_mem ha)
  have hh := order_node x.children
  rw [node_children,h,total_cons] at hh
  rw [gamma_root hx w,← hj,pow_right_comm _ j]
  apply pow_lt_pow_left₀ _ zero_le (ho ▸ z.order_pos.ne')
  rw [L_eq,h,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_X,eval_mul,eval_X,eval_mul,map_mul,map_mul,hh,pow_succ',pow_add]
  have hp := zero_lt_one.trans ht
  apply mul_lt_mul_of_pos_left _ hp
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (natural_forest hw ht hj.symm h') zero_le)
  exact mul_lt_mul_of_pos_right (whole_drop hw ht ho he hz) (pow_pos hp _)

theorem big_value (hw : Place.Base (lower π (j-1)) w)
    (hs : Short j x) (ht : 1 < w t) (hu : w (π (p j)) < w t^j)
    (hx : (x.D.map π).IsRoot t) : w (π x.U) = w t^x.order := by
  have he := close_core hw ht hu hs (rfl : x.order = _)
  rw [gamma_root hx w,near_value (he.trans_eq (map_pow w t _).symm),map_pow]

end StanleyM3.HFT.Low
