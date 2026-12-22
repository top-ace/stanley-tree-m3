module
public import StanleyM3.HFT.ForwardSlope
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

theorem filter_size (j : ℕ) (s : Multiset RTree) :
    (s.filter (fun x => x.order = j)).card = count j s := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons x s ih =>
    by_cases h : x.order = j <;>
      simp [h,count,add_comm] at ih ⊢ <;> exact ih

theorem two_children (hs : Short j x) (hk : count j x.children = 2) :
    ∃ v y z : RTree, Short (j-1) v ∧ y.order = j ∧ z.order = j ∧
      x.order = v.order+2*j ∧ x.L = v.L * (y.D*z.D) := by
  let l := x.children.filter (fun z => z.order ≠ j)
  let s := x.children.filter (fun z => z.order = j)
  have h : s+l = x.children := Multiset.filter_add_not _ _
  obtain ⟨y,z,e⟩ := Multiset.card_eq_two.mp ((filter_size j x.children).trans hk)
  change s = _ at e
  have hy : y.order = j := (Multiset.mem_filter.mp (show y ∈ s by simp [e])).2
  have hz : z.order = j := (Multiset.mem_filter.mp (show z ∈ s by simp [e])).2
  rw [e] at h
  refine ⟨node l,y,z,?_,hy,hz,?_,?_⟩
  · intro a ha
    rw [children_node] at ha
    obtain ⟨hm,hn⟩ := Multiset.mem_filter.mp ha
    exact Nat.le_sub_one_of_lt ((hs _ hm).lt_of_ne hn)
  · have ho := order_node x.children
    rw [node_children,← h] at ho
    rw [Multiset.insert_eq_cons,Multiset.cons_add,Multiset.singleton_add] at ho
    rw [total_cons,total_cons,hy,hz] at ho
    rw [order_node]; omega
  rw [L_eq,L_eq,children_node,← h,Multiset.map_add,Multiset.prod_add]
  simp
  ring

omit [CharZero E] in
theorem affine_width {K : Type} [Field K] [Algebra K E] (a b : K[X]) (u : E) :
    Width K u 1 (a.map (algebraMap K E)+b.map (algebraMap K E)*C u) := by
  intro i
  refine ⟨C (a.coeff i) + C (b.coeff i)*X,(natDegree_add_le _ _).trans ?_,?_⟩
  · exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  rw [map_add,map_mul,aeval_X,aeval_C,aeval_C,coeff_add,coeff_mul_C,coeff_map,coeff_map]

theorem core_pair (π : R →+* E) (hs : Short j x) (hk : count j x.children = 2) :
    ∃ A B : E[X], x.L.map π = A + B*C (π (p j)^2) ∧
      Width (lower π (j-1)) (π (p j)) 1 A ∧ B.Monic ∧ B.natDegree = x.order-2*j := by
  obtain ⟨v,y,z,hv,hy,hz,ho,he⟩ := two_children hs hk
  have hv' : Width (lower π (j-1)) (π (p j)) 0 (v.L.map π) := by
    rw [← core_coord π hv]
    exact width_map _ _
  have ha := hv'.mul (affine_width (partA π j y*partA π j z)
    (partA π j y+partA π j z) (π (p j)))
  rw [zero_add] at ha
  refine ⟨_,v.L.map π,?_,ha,v.L_monic.map π,by rw [v.L_monic.natDegree_map,v.L_degree]; omega⟩
  rw [he,Polynomial.map_mul,Polynomial.map_mul,remove_top hy,remove_top hz,Polynomial.map_add,
    Polynomial.map_add,Polynomial.map_C,← coord_back π (low_A j y),← coord_back π (low_A j z),
    Polynomial.map_mul,Polynomial.map_add,map_pow]
  unfold partA
  ring


theorem drop_six (hs : Short j x) (hk : count j x.children = 2)
    (hs' : Short j y) (hk' : count j y.children = 2) (ho : x.order = y.order)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) (hi : x.order-2*j ≤ i) :
    w ((x.L.map π-y.L.map π).coeff i) ≤ w (π (p j)) := by
  obtain ⟨A,B,he,ha,hb,hd⟩ := core_pair π hs hk
  obtain ⟨A',B',he',ha',hb',hd'⟩ := core_pair π hs' hk'
  have e : B.coeff i = B'.coeff i := by
    rw [ho] at hd hi
    rcases hi.eq_or_lt with h|h
    · rw [← h,← hd,hb.coeff_natDegree,hd,← hd',hb'.coeff_natDegree]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),coeff_eq_zero_of_natDegree_lt (hd'.trans_lt h)]
  have hv := width_value (ha.sub ha') hw hu i
  rw [pow_one,coeff_sub] at hv
  rwa [he,he',coeff_sub,coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,e,add_sub_add_right_eq_sub]

end StanleyM3.HFT.Low
