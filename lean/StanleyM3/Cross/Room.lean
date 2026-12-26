module
public import StanleyM3.Cross.Residual

/-! Room estimates for the paired rows. Removing two entries from
one row leaves at most (m−3)(k−1) contact weight. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {t : Fin m}

theorem remove_two_bound {f : Fin m → ℕ} (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t)
    (hf : ∀ j ≠ i,f j ≤ k) :
    ∑ j ∈ univ.erase i,f j ≤ f b + f t + (m-3)*k := by
  let S := ((univ.erase i).erase b).erase t
  have hc : S.card=m-3 := by
    rw [show S=((univ.erase i).erase b).erase t from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨ht,mem_erase.mpr ⟨hi'.symm,mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hi.symm,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin];omega
  have hh : ∑ j ∈ S,f j ≤ (m-3)*k := calc
    _ ≤ ∑ _ ∈ S,k := sum_le_sum fun j hj =>
      hf j (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1
    _ = _ := by rw [sum_const,hc,smul_eq_mul]
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨ht,mem_erase.mpr
      ⟨hi'.symm,mem_univ _⟩⟩ : t ∈ (univ.erase i).erase b),← add_assoc]
  exact Nat.add_le_add_left hh _

theorem remove_one_bound {f : Fin m → ℕ} (hi : i ≠ b) (hf : ∀ j ≠ i,f j ≤ k) :
    ∑ j ∈ univ.erase i,f j ≤ f b + (m-2)*k := by
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i)]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ ∈ (univ.erase i).erase b,k := sum_le_sum fun j hj => hf j (mem_erase.mp
      (mem_of_mem_erase hj)).1
    _ = _ := by
      have hh := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (Fin m) from ⟨i,b,hi⟩)
      rw [Fintype.card_fin] at hh
      rw [sum_const,two_zeros hi hh,smul_eq_mul]

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem Opening.min_row (i : Fin m) : ∃ j, i ≠ j ∧ heights k x i j=H := by
  obtain ⟨t,b,hn,he⟩ := q.achieved
  by_contra! h
  have hh (j : Fin m) : Agree (H+1) (top a k x j) (top a k x i) := by
    by_cases hj : i=j
    · subst j;exact Agree.refl _ _
    have h₁ := h j hj
    have h₂ := q.least i j hj
    exact (agree_sub.mp (q.top_contact hj).1).symm.mono
      (by unfold heights at h₁ ⊢;omega)
  exact (q.top_contact hn).2 (agree_zero.mp (agree_sub.mpr ((hh t).trans (hh b).symm))
    _ (by unfold heights;rw [← he];exact Nat.lt_succ_self _))

theorem Opening.sharp_row (i : Fin m) : rowSum k x i ≤ H+(m-2)*(k-1) := by
  obtain ⟨j,hn,hh⟩ := q.min_row i
  rw [← hh]
  exact remove_one_bound (f:=heights k x i) hn (fun u hu =>
    Nat.le_sub_one_of_lt (q.between hu.symm).2)

theorem Opening.sharp_order (i : Fin m) :
    2*k+s+m ≤ orders x y i + H := by
  have he := q.weights i
  have hw := q.roomy
  have hh := q.sharp_row i
  have hm := q.three
  have hk := q.positive
  have h₁ : (m-2)*k+2*k=m*k := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have h₂ : (m-2)*(k-1)+(m-2)=(m-2)*k := by
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  unfold orders
  omega

theorem Opening.triple_room (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t) :
    2*k+heights k x t b <
      s+heights k x t b+a+1-w+heights k x i b+heights k x i t := by
  have hp := (q.order_bounds i).2
  have he := q.weights i
  have hh : rowSum k x i ≤ heights k x i b + heights k x i t + (m-3)*k :=
    remove_two_bound (f:=heights k x i) ht hi hi' fun j hj => (q.between hj.symm).2.le
  have hm := q.three
  have h₁ : (m-3)*k+2*k=(m-1)*k := by
    rw [← Nat.add_mul,show m-3+2=m-1 by omega]
  unfold orders at hp
  omega

theorem Opening.top_degree (i : Fin m) : (wt (top a k x i)).natDegree ≤ k :=
  (slope_bound (q.left_order i) _).trans (by have := q.half;omega)

theorem Opening.triangle_degree (r : ℕ) (b t i : Fin m) :
    (wt (triangle (top a k x) (col r x) b t i)).natDegree ≤ a-r+k := by
  have hv (j : Fin m) : (wt ((col r x j-col r x b)*(top a k x t-top a k x b))).natDegree ≤ a-r+k := by
    rw [map_mul,map_sub,map_sub]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_sub_le ..).trans (max_le (slope_bound (q.left_order j) r)
        (slope_bound (q.left_order b) r))) ((natDegree_sub_le ..).trans
          (max_le (q.top_degree _) (q.top_degree _))))
  rw [triangle,map_sub]
  apply (natDegree_sub_le ..).trans
  refine max_le (hv _) ?_
  rw [map_mul,map_sub,map_sub]
  exact natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_sub_le ..).trans (max_le (slope_bound (q.left_order t) r)
      (slope_bound (q.left_order b) r))) ((natDegree_sub_le ..).trans
        (max_le (q.top_degree _) (q.top_degree _))))

theorem PairedMark.exact_minor (hr : PairedMark a k r x y) (hb : a-r ≤ k+H)
    (b t i : Fin m) : triangle (top a k x) (col r x) b t i=0 := by
  by_cases ht : t=b
  · subst t;simp [triangle]
  by_cases hi : i=b
  · subst i;exact (triangle_zero ..).1
  by_cases hi' : i=t
  · subst i;exact (triangle_zero ..).2
  have hl := (q.between ht).1
  have hh := q.triple_room ht hi hi'
  apply (hr.strong_minor q ht hi hi').eq_of_bound
  · exact (q.triangle_degree ..).trans_lt (by omega)
  rw [map_zero,natDegree_zero];omega

end StanleyM3.Cross
