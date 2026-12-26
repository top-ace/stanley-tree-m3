module
public import StanleyM3.SixDetails.RawSlope
public import StanleyM3.GeoRows.Path

/-! The two identities at the first mismatch in the original ring,
before any specialization.  The common off-path product is a unit
for the weight filtration.  The degree bounds then give exact sums. -/
@[expose] public section
noncomputable section
namespace StanleyM3.SixDetails
open Polynomial Finset RTree M3 StanleyM3.Path
open Cross (Opening Mismatch underneath)
open Pairing (CostLow)
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k w H d e δ n r : ℕ} {l h u v : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {F : R}

def tip (x y : Fin m → RTree) (k δ : ℕ) (i : Fin m) :=
  (underneath k δ (x i)).Q-(underneath k δ (y i)).Q

def markDiff (x y : Fin m → RTree) (a k δ : ℕ) (i : Fin m) :=
  slope (a-k-δ) (x i)-slope (a-k-δ) (y i)

theorem tip_low (x y : Fin m → RTree) (k δ : ℕ) (i : Fin m) :
    Agree 1 (tip x y k δ i) 0 := by
  rw [tip,agree_sub]
  intro j hj
  rw [show j=0 by omega,(bounds _).2,(bounds _).2]

variable (q : Mismatch a m s c k w H k d e δ l h u v x y W P)
include q

theorem mark_zero : (∑ i,markDiff x y a k δ i)=0 := by
  apply raw_slope_sum q.toOpening
  have hd := q.short.trans_lt (q.height.trans_le q.width)
  have hm := Nat.mul_le_mul_right k (by have := q.three;omega : 2≤m-1)
  omega

theorem tip_degree (i : Fin m) : (wt (tip x y k δ i)).natDegree ≤ δ := by
  rw [tip,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((bounds _).1.trans_eq (Many.arrival_order q (q.left_mem i)))
    ((bounds _).1.trans_eq (Many.arrival_order q (q.right_mem i))))

theorem mark_attach (b i : Fin m) : Agree (d+δ) (markDiff x y a k δ i)
    (off (P b)*(W i).P*tip x y k δ i) := by
  have h := q.reaches.unpaired_low i q.prior q.arrives
  rw [q.left_trunk,GeoRows.common_path q i b] at h
  exact h

theorem weighted_zero : (∑ i,(W i).P*tip x y k δ i)=0 := by
  obtain ⟨b,_,_⟩ := q.achieved
  have h := agree_sum (s:=univ) (fun i _ => mark_attach q b i)
  rw [mark_zero q] at h
  have hv : Agree (d+δ) ((∑ i,(W i).P*tip x y k δ i)*off (P b)) (0*off (P b)) := by
    rw [zero_mul,mul_comm,mul_sum]
    simpa only [mul_assoc] using h.symm
  apply (hv.cancel (off_start _)).eq_of_bound
  · rw [map_sum]
    refine (natDegree_sum_le_of_forall_le _ _ (n:=d-1+δ) ?_).trans_lt
      (by have := q.height;omega)
    intro i _
    rw [map_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (Nat.le_sub_one_of_lt ((W i).P_degree.trans_eq (q.size i))) (tip_degree q i))
  rw [map_zero,natDegree_zero];have := q.distance;omega

theorem tip_zero : (∑ i,tip x y k δ i)=0 := by
  obtain ⟨b,_,_⟩ := q.achieved
  have hh (i : Fin m) : Agree δ (W i).P (W b).P := by
    by_cases hi : i=b
    · rw [hi];exact Agree.refl _ _
    exact (agree_sub.mp (q.contacts i b hi).1).mono (q.short.trans (q.drop_bounds hi).1)
  have hv (i) : Agree (δ+1) ((W i).P*tip x y k δ i) ((W b).P*tip x y k δ i) := by
    rw [← agree_sub,← sub_mul]
    exact (agree_sub.mpr (hh i)).vanish_mul (tip_low x y k δ i)
  have h := agree_sum (s:=univ) (fun i _ => hv i)
  rw [weighted_zero q,← mul_sum,mul_comm] at h
  have he : Agree (δ+1) (∑ i,tip x y k δ i) 0 := by
    apply Agree.cancel (H:=(W b).P)
    · rw [zero_mul];exact h.symm
    exact starts_zero.mpr ((P_zero _).trans_ne one_ne_zero)
  apply he.eq_of_bound
  · rw [map_sum]
    exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ => tip_degree q i)
  rw [map_zero,natDegree_zero];omega

theorem twosums (b : Fin m) :
    (∑ i,markDiff x y a k δ i)=0 ∧
    (∑ i,tip x y k δ i)=0 ∧
    (∑ i,(W i).P*tip x y k δ i)=0 ∧
    ∀ i,Agree (d+δ) (markDiff x y a k δ i) (off (P b)*(W i).P*tip x y k δ i) :=
  ⟨mark_zero q,tip_zero q,weighted_zero q,mark_attach q b⟩

end StanleyM3.SixDetails
