module
public import StanleyM3.HFT.DirectionsAtInfinity
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

theorem linear_child (hz : z.order ≤ j) (he : i+j = z.order) :
    (lin z.D).coeff i = if z.order = j then 1 else 0 := by
  have e : z.order = j := by omega
  rw [ite_eq_left e,show i = 0 by omega,coeff_lin,D_eq,coeff_add,core_zero,zero_add,
    coeff_C_zero,linear_U]

theorem forest_count (hj : 0 < j) (hs : ∀ z ∈ s, z.order ≤ j)
    (hi : i+j = total s) :
    (lin (s.map D).prod).coeff i = (count j s : ℚ) := by
  induction s using Multiset.induction_on generalizing i with
  | empty => rw [total_zero] at hi; omega
  | cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self ..)
    have hrest : ∀ w ∈ s, w.order ≤ j := fun _ hw => hs _ (Multiset.mem_cons_of_mem hw)
    rw [total_cons] at hi
    rw [Multiset.map_cons,Multiset.prod_cons,lin_mul,aug_D,aug_forest,coeff_add,
      coeff_X_pow_mul',coeff_mul_X_pow',add_comm]
    simp only [count,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add]
    congr 1
    · split
      · rw [linear_child hz (by omega)]; split <;> simp
      · rw [ite_eq_right (by omega : z.order ≠ j),Nat.cast_zero]
    · split
      · exact ih hrest (by omega)
      · have h : count j s = 0 := by
          unfold count
          apply Multiset.sum_eq_zero
          intro a ha
          obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp ha
          have := order_le_total hw
          exact ite_eq_right (by omega)
        unfold count at h
        rw [h,Nat.cast_zero]

theorem child_count (hs : Short j x) (hj : 0 < j) (hi : j < x.order) :
    (lin x.L).coeff (x.order-j) = (count j x.children : ℚ) := by
  have he := order_node x.children
  rw [node_children] at he
  rw [L_eq,lin_mul,lin_X,zero_mul,add_zero,Polynomial.map_X,
    show x.order-j = (x.order-j-1)+1 by omega,coeff_X_mul]
  exact forest_count hj hs (by omega)

theorem common_count [IsAlgClosed E] (d : Data π r j l m) (h : 2*j < r)
    (hx : x ∈ l+m) (ho : x.order = r) (hy : y ∈ l+m) (ho' : y.order = r) :
    count j x.children = count j y.children := by
  have he := child_count (short_of_max d.toSizes hx ho le_rfl) d.pos (d.lt.trans_eq ho.symm)
  have hf := child_count (short_of_max d.toSizes hy ho' le_rfl) d.pos (d.lt.trans_eq ho'.symm)
  rw [ho,coeff_lin,common d y hy ho' x hx ho _ (by omega),← coeff_lin,← ho',hf] at he
  exact_mod_cast he.symm

theorem count_zero : count j s = 0 ↔ ∀ z ∈ s, z.order ≠ j := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons z s ih =>
    simp only [count,Multiset.map_cons,Multiset.sum_cons,Nat.add_eq_zero_iff] at ih ⊢
    by_cases h : z.order = j <;> simp [h,ih]


theorem child_factor (hz : z ∈ x.children) : X*z.D ∣ x.L := by
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  rw [L_eq,hs,Multiset.map_cons,Multiset.prod_cons,← mul_assoc]
  exact dvd_mul_right _ _

theorem separated (hxy : x ≠ y) (he : x.order = y.order)
    (ha : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (hz : z ∈ x.children) (ho : z.order = j) : z ∉ y.children := by
  intro hy
  have hne : x.L-y.L ≠ 0 := fun h => hxy (core_inj he (sub_eq_zero.mp h))
  have hn := natDegree_le_of_dvd (dvd_sub (child_factor hz) (child_factor hy)) hne
  rw [natDegree_mul X_ne_zero z.D_monic.ne_zero,natDegree_X,D_degree,ho] at hn
  have hd : (x.L-y.L).natDegree ≤ j := by
    exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [coeff_sub,ha i hi,sub_self])
  omega

omit [CharZero E] in
theorem child_not_root (hn : π x.U ≠ 0) (hz : z ∈ x.children)
    (hx : (x.D.map π).IsRoot t) (ht : (z.D.map π).IsRoot t) : False := by
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  rw [IsRoot.def,D_eq,L_eq,hs,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_add,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_mul,eval_add,eval_C,eval_mul,
    eval_mul,IsRoot.def.mp ht,zero_mul,mul_zero,zero_add] at hx
  exact hn hx

omit [CharZero E] in
theorem root_exists [IsAlgClosed E] (π : R →+* E) (x : RTree) : ∃ t, (x.D.map π).IsRoot t := by
  apply IsAlgClosed.exists_root
  intro he
  have hd : (x.D.map π).natDegree = 0 := by rw [natDegree,he]; rfl
  rw [x.D_monic.natDegree_map,D_degree] at hd
  exact x.order_pos.ne' hd

end StanleyM3.HFT.Low
