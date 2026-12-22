module
public import StanleyM3.HFT.Unused
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

def A (j : ℕ) (x : RTree) := x.D.map (cut (j-1)).toRingHom
def core (j : ℕ) (x : RTree) := x.L.map (cut (j-1)).toRingHom
def theta (j : ℕ) (x : RTree) := x.L.coeff j
def Missing (j : ℕ) (x : RTree) := ∀ z ∈ x.children, z.order ≠ j
def WithChild (j : ℕ) (x z v : RTree) :=
  z.order = j ∧ x.children = z ::ₘ v.children

theorem shape (x : RTree) (j : ℕ) : Missing j x ∨ ∃ z v, WithChild j x z v := by
  by_cases h : Missing j x
  · exact .inl h
  unfold Missing at h
  push Not at h
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  exact .inr ⟨z,node s,he,by rw [children_node,hs]⟩

theorem short_missing (hs : Short j x) (hm : Missing j x) : Short (j-1) x :=
  fun z hz => Nat.le_sub_one_of_lt (lt_of_le_of_ne (hs z hz) (hm z hz))

theorem upper_order (h : WithChild j x z v) : x.order = j+v.order := by
  have hx := order_node x.children
  have hv := order_node v.children
  rw [node_children,h.2,total_cons,h.1] at hx
  rw [node_children] at hv
  omega

theorem unique_child (h : WithChild j x z v) (hb : x.order < 2*j)
    (hy : y ∈ x.children) (ho : y.order = j) : y = z := by
  rw [h.2,Multiset.mem_cons] at hy
  rcases hy with e|e
  · exact e
  · have := upper_order h
    have := child_lt e
    omega

theorem cut_nested {n r : ℕ} (h : n ≤ r) (a : R) : cut n (cut r a) = cut n a := by
  have he : (cut n).comp (cut r) = cut n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ r
    · rw [cut_p hi.1 hi.2]
    · have hi' : ¬(1 ≤ i ∧ i ≤ n) := by omega
      simp [cut,p,hi,hi']
  exact DFunLike.congr_fun he a

theorem monic_A (j : ℕ) (x : RTree) : (A j x).Monic := x.D_monic.map _
theorem deg_A (j : ℕ) (x : RTree) : (A j x).natDegree = x.order :=
  (x.D_monic.natDegree_map _).trans x.D_degree

theorem completion_sum (x : RTree) (hr : x.order ≤ r) :
    x.U = ∑ i ∈ Finset.Ico 1 (r+1), p i * x.L.coeff i := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [U_range rfl,show Finset.range x.order = Finset.Ico 0 x.order by ext; simp]
    simpa using (Finset.sum_Ico_reflect (fun i => p i * x.L.coeff i) 0
      (m := x.order) (n := x.order) (by omega))
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega),← ih,
      coeff_eq_zero_of_natDegree_lt (by rw [L_degree]; omega),mul_zero,add_zero]

theorem remove_top {x : RTree} (ho : x.order = j) :
    x.D = A j x + C (p j) := by
  have he : Short (j-1) x := fun y hy =>
    Nat.le_sub_one_of_lt ((child_lt hy).trans_eq ho)
  have ht := translated_eq ho he (show j-1 < j by have := x.order_pos; omega)
  rw [translated,Nat.sub_add_cancel (show 1 ≤ j by have := x.order_pos; omega),
    Finset.Ico_self,Finset.sum_empty,add_zero] at ht
  unfold A
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,cut_core he,add_assoc,← map_add]
  exact congrArg (x.L + C ·) (by change x.U = cut (j-1) x.U + p j; rw [ht]; ring)

theorem split_core (h : WithChild j x z v) (hb : x.order < 2*j) :
    x.L = core j x + C (p j) * v.L := by
  have hd : v.order ≤ j-1 := by have := upper_order h; omega
  have e : x.L = v.L * z.D := by
    rw [L_eq,h.2,Multiset.map_cons,Multiset.prod_cons,L_eq]; ring
  unfold core
  rw [e,Polynomial.map_mul,cut_core (fun y hy => (child_lt hy).le.trans hd),
    show z.D.map (cut (j-1)).toRingHom = A j z from rfl,remove_top h.1]
  ring


/-- The j component can meet the root, or be the entire j-child. -/
theorem split_U (hsx : Short j x) {J : R[X]} (hj : j ≤ x.order) (hj0 : 0 < j)
    (he : x.L = core j x + C (p j) * J) :
    cut j x.U = cut (j-1) x.U + p j *
      (theta j x + ∑ i ∈ Finset.Ico 1 j, p i * J.coeff i) := by
  have hc (i : ℕ) : x.L.coeff i = cut (j-1) (x.L.coeff i) + p j * J.coeff i := by
    have := congrArg (fun Q : R[X] => Q.coeff i) he
    rw [coeff_add,core,coeff_map,coeff_C_mul] at this
    exact this
  have ht := cut_coeff hsx
  have hs : Finset.Ico 1 (x.order+1) =
      Finset.Ico 1 (j+1) ∪ Finset.Ico (j+1) (x.order+1) := by
    ext i; simp only [Finset.mem_union,Finset.mem_Ico]; omega
  rw [completion_sum x le_rfl,hs,Finset.sum_union (by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Ico]; omega),
    Finset.sum_Ico_succ_top hj0,map_add,map_add,map_add,map_add]
  have hz (n : ℕ) (hn : n ≤ j) :
      cut n (∑ i ∈ Finset.Ico (j+1) (x.order+1), p i * x.L.coeff i) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_Ico.mp hi
    rw [map_mul,show cut n (p i) = 0 by simp [cut,p,show ¬ i ≤ n by omega],zero_mul]
  have hl :
      cut j (∑ i ∈ Finset.Ico 1 j, p i * x.L.coeff i) =
      cut (j-1) (∑ i ∈ Finset.Ico 1 j, p i * x.L.coeff i) +
      p j * (∑ i ∈ Finset.Ico 1 j, p i * J.coeff i) := by
    rw [map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_Ico.mp hi
    rw [map_mul,map_mul,cut_p this.1 (by omega),cut_p this.1 (by omega),ht]
    exact (congrArg (p i * ·) (hc i)).trans (by ring)
  rw [hz _ le_rfl,hz _ (Nat.sub_le _ _),hl,map_mul,map_mul,cut_p hj0 le_rfl,ht,
    show cut (j-1) (p j) = 0 by simp [cut,p,show ¬ j ≤ j-1 by omega],theta]
  ring

theorem splitD (hs : Short j x) (hj : j < x.order) (hj0 : 0 < j)
    {J : R[X]} (he : x.L = core j x + C (p j) * J) :
    x.D = A j x + C (p j) *
      (J + C (theta j x + ∑ i ∈ Finset.Ico 1 j, p i * J.coeff i)) +
      C (translated x.order j x) := by
  have eq := split_U hs hj.le hj0 he
  rw [translated_eq rfl hs hj,A,D_eq,Polynomial.map_add,Polynomial.map_C,eq]
  change _ = core j x + C (cut (j-1) x.U) + _ + _
  rw [he]
  simp only [map_add,map_mul,map_sub]; ring

theorem missing_form (hs : Short j x) (hj : j < x.order) (hj0 : 0 < j)
    (hm : Missing j x) :
    x.D = A j x + C (p j) * C (theta j x) + C (translated x.order j x) := by
  have eq : x.L = core j x + C (p j) * 0 := by
    rw [core,cut_core (short_missing hs hm),mul_zero,add_zero]
  simpa using splitD hs hj hj0 eq

theorem child_form (hs : Short j x) (h : WithChild j x z v) (hb : x.order < 2*j) :
    x.D = A j x + C (p j) * (v.D + C (theta j x)) + C (translated x.order j x) := by
  have hvo := upper_order h
  have := v.order_pos
  rw [splitD hs (by omega) (by omega) (split_core h hb),D_eq (x := v),
    show (∑ i ∈ Finset.Ico 1 j, p i * v.L.coeff i) = v.U by
      simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using (completion_sum v (show v.order ≤ j-1 by omega)).symm]
  simp only [map_add]; ring

end StanleyM3.HFT.High
