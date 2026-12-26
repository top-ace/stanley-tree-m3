module
public import StanleyM3.GeoRows.Path

/-! Recompute the contacts after rational specialization.  The common
factor of the path products has invertible constant coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

def contact (Z : Fin m → T) (i j : Fin m) := (Z i-Z j).natTrailingDegree

theorem contact_symm (Z : Fin m → T) (i j : Fin m) :
    contact Z i j=contact Z j i := by
  rw [contact,contact,← neg_sub,natTrailingDegree_neg]

theorem contact_exact {Z : Fin m → T} (hn : Z i≠Z j) :
    X^(contact Z i j) ∣ Z i-Z j ∧ (Z i-Z j).coeff (contact Z i j)≠0 :=
  ⟨X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h,
    trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr hn)⟩

theorem contact_small {Z R : Fin m → T} {U : T} (hu : U.coeff 0≠0)
    (hd : ∀ i, (R i).natDegree < d) (he : ∀ i, Z i=U*R i) (hn : Z i≠Z j) :
    contact Z i j < d := by
  by_contra! h
  have hm : Disjoint.Close d (U*R i) (U*R j) := by
    rw [← he,← he]
    exact Disjoint.mono_dvd (contact_exact hn).1 h
  have hh : Van d (R i-R j) := hm.cancel hu
  apply hn
  rw [he,he,sub_eq_zero.mp (hh.kill ((natDegree_sub_le ..).trans_lt (max_lt (hd i) (hd j))))]

variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem rational_point :
    ∃ ξ : ℚ, (∀ i, Arow (fun _ => ξ) x i ≠ Arow (fun _ => ξ) y i) ∧
      Function.Injective (pointAt (fun _ => ξ) x k) ∧
      ∃ i, newAt (fun _ => ξ) x y k δ i ≠ 0 := by
  let motifs (p : Fin m × Fin m) := (W p.1,W p.2)
  let bases (i) := (x i,y i)
  let tips (i) := (underneath k δ (x i),underneath k δ (y i))
  obtain ⟨ξ,hξ⟩ := pick_pairs (univ.image bases ∪ univ.image motifs ∪ univ.image tips)
  refine ⟨ξ,?_,?_,?_⟩
  · intro i
    have ho := (q.left_order i).trans (q.right_order i).symm
    rw [Arow,Arow,← sub_ne_zero,read_sub ho,sub_ne_zero]
    exact hξ (bases i) (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
      ho (q.separate (q.paired.mem_left i) (q.paired.mem_right i))
  · intro i j he
    by_contra hn
    have hu : readAt (fun _ => ξ) (off (P j))≠0 := by
      intro hz
      have ht := congrArg (fun A : T => A.coeff 0) hz
      simp [readAt_coeff,off_zero] at ht
    rw [pointAt,pointAt,q.left_trunk,q.left_trunk,common_path q i j,map_mul,map_mul] at he
    exact hξ (motifs (i,j))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
      ((q.size i).trans (q.size j).symm) (q.inj.ne hn) (mul_left_cancel₀ hu he)
  obtain ⟨i,hi⟩ := q.wrong
  have ho := (arrival_order q (q.left_mem i)).trans (arrival_order q (q.right_mem i)).symm
  refine ⟨i,?_⟩
  rw [newAt,map_sub,read_sub ho,sub_ne_zero]
  exact hξ (tips i) (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) ho hi

theorem contact_bounds (hξ : Function.Injective (pointAt (fun _ => ξ) x k)) (hn : i≠j) :
    δ ≤ contact (pointAt (fun _ => ξ) x k) i j ∧
    contact (pointAt (fun _ => ξ) x k) i j < d := by
  obtain ⟨_,_,hu,hd,he⟩ := common_factor q ξ
  refine ⟨?_,contact_small hu hd he (hξ.ne hn)⟩
  by_contra! ht
  apply (contact_exact (hξ.ne hn)).2
  have hv := (q.trunk_start hn).1.mono (q.short.trans (q.drop_bounds hn).1)
  rw [pointAt,pointAt,← map_sub]
  exact (readAt_low _ hv).at_zero ht

theorem selected (hm : 4 ≤ m) (hξ : Function.Injective (pointAt (fun _ => ξ) x k))
    (hw : ∃ i, newAt (fun _ => ξ) x y k δ i ≠ 0) :
    ∃ u, Sheet d δ u (Arow (fun _ => ξ) x) (Arow (fun _ => ξ) y)
      (Erow (fun _ => ξ) (a-k) x) (Erow (fun _ => ξ) (a-k-δ) x) (Erow (fun _ => ξ) (a-k-δ) y)
      (pointAt (fun _ => ξ) x k) (newAt (fun _ => ξ) x y k δ)
      (contact (pointAt (fun _ => ξ) x k)) := by
  let Z := pointAt (fun _ => ξ) x k
  let pairs := univ.filter fun p : Fin m × Fin m => p.1≠p.2
  have hp (i j : Fin m) : (i,j) ∈ pairs ↔ i≠j := by simp [pairs]
  obtain ⟨i,j,hn,_⟩ := q.achieved
  obtain ⟨⟨b,t⟩,hb,hmin⟩ := exists_min_image pairs (fun p => contact Z p.1 p.2)
    ⟨(i,j),(hp i j).mpr hn⟩
  have ht := (hp b t).mp hb
  have ⟨hu,hd⟩ := contact_bounds q hξ ht
  refine ⟨_,hm,q.distance,hu,hd,contact_symm _,?_,⟨b,t,ht,rfl⟩,?_,
    fun i j h => contact_exact (hξ.ne h),?_,?_,?_,common_next q _,arrival q _,
    fun i => (gap_short q ξ i).le,hw,(chart q hm).strip _ (by have := q.width;have := q.beyond;omega)⟩
  · exact fun i j h => ⟨hmin (i,j) ((hp i j).mpr h),(contact_bounds q hξ h).2⟩
  · intro i j h
    have hc := (contact_bounds q hξ h).2.trans_le q.width
    have ⟨hz,hz'⟩ := contact_exact (hξ.ne h)
    rw [initial_mark q]
    have hv : Van k (X^k*C ((Arow (fun _ => ξ) x i).coeff k-(Arow (fun _ => ξ) x j).coeff k)) :=
      dvd_mul_right _ _
    exact ⟨dvd_add hz (hv.down hc.le).dvd,by rw [coeff_add,hv.at_zero hc,add_zero];exact hz'⟩
  · exact fun i => (common_trunk (x:=x) (J:=k) _ i).trans_ne one_ne_zero
  · exact fun i j => ((raw_low q _ i j).down q.width).dvd
  exact fun i => ((diag_low q _ i).down ((Nat.add_le_add_right q.width _).trans (q.limit i))).dvd

end StanleyM3.GeoRows
