module
public import StanleyM3.GeoRows.Read

/-! At the first cut all branches have the same path up to the last
frame.  The convolution kernel of that path is therefore common. -/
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

open StanleyM3.Disjoint.Conv (kernel tail tail_mul host tail_coeff kernel_zero)
variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem common_path (i j : Fin m) : P i=P j := by
  have hk := q.half
  have hd := q.height
  have hP (t : Fin m) : route (x t) (k-d)=P t :=
    (identify (by rw [q.left_order];omega) (by have := q.length t;omega)
      (q.left_plug t).symm).1
  have he := q.failure.before.upper.same (q.left_mem i) (q.left_mem j)
    ((q.left_order i).trans (q.left_order j).symm)
  rw [← hP,← hP,he.route_eq (by omega : k-d ≤ k-1) (by rw [q.left_order];omega)]

theorem lower_mark (i j : Fin m) (hn : n<δ) :
    markAt (lower (x i) k) n=markAt (lower (x j) k) n := by
  have hp := (q.prior _ (q.left_mem i) _ (q.left_mem j)).mono (show n≤δ-1 by omega)
  have hs := q.below_common (q.left_mem i) (q.left_mem j)
  have hh := q.reaches.lower_half
  have he := (marks_through hp.order (by rw [q.left_below];omega : 2*n<(lower (x i) k).order)).mpr
    ⟨hp,hs.mono (hn.trans_le q.short)⟩ n le_rfl
  exact congrArg geom he

theorem common_factor (ξ : ℚ) :
    ∃ (U : T) (R : Fin m → T), U.coeff 0 ≠ 0 ∧
      (∀ i, (R i).natDegree < d) ∧ ∀ i, pointAt (fun _ => ξ) x k i=U*R i := by
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  refine ⟨readAt (fun _ => ξ) (off (P b)),fun i => readAt (fun _ => ξ) (W i).P,?_,?_,?_⟩
  · rw [readAt_coeff,off_zero,map_one];exact one_ne_zero
  · exact fun i => (readAt_deg ..).trans_lt ((W i).P_degree.trans_eq (q.size i))
  intro i
  rw [pointAt,q.left_trunk,common_path q i b,map_mul]

theorem point_eval (ξ : ℚ) (i j : Fin m) :
    (pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k j).eval 1=0 := by
  rw [pointAt,pointAt,q.left_trunk,q.left_trunk,common_path q i j,← map_sub,
    ← mul_sub,map_mul,map_sub,eval_mul,eval_sub ((q.size i).trans (q.size j).symm),mul_zero]

theorem difference (ξ : ℚ) (i j : Fin m) :
    Van k (Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x j) :=
  (raw_low q _ i j).trans (raw_low q _ j j).symm

theorem full_path (b i : Fin m) (hn : n<δ) :
    geom (M3.slope (a-(k+n)) (x i))-geom (M3.slope (a-(k+n)) (x b)) =
      PowerSeries.coeff n (kernel (P b) * tail k (geom (x i).Q-geom (x b).Q)) +
      (geom (product (x i) k)-geom (product (x b) k)) * markAt (lower (x b) k) n := by
  have hp : x i=plug (P b) (link (W i) (lower (x i) k)) := by
    rw [← common_path q i b];exact q.left_plug i
  have h := host (P b) ((q.size i).trans (q.size b).symm)
    ((q.left_below i).trans (q.left_below b).symm)
    (by rw [q.left_below,q.size,q.length];have := q.beyond;omega) (lower_mark q i b hn)
  have he := Disjoint.geom_close ((q.rho_uniform i b).trans (q.rho_uniform b b).symm)
  rw [← hp,← q.left_plug b,q.size,q.length,← geom_sub ((q.left_order i).trans
    (q.left_order b).symm),tail_mul _ he,lower_mark q i b hn,markAt,markAt,
    E_eq (q.left_order i),E_eq (q.left_order b)] at h
  rw [q.left_trunk,q.left_trunk,common_path q i b,map_mul geom,map_mul geom,← mul_sub]
  exact h

theorem row_formula (ξ : ℚ) (b i : Fin m) (hn : n<δ) :
    Erow (fun _ => ξ) (a-(k+n)) x i-Erow (fun _ => ξ) (a-(k+n)) x b =
      (∑ r ∈ range (n+1),
        atXi ξ (PowerSeries.coeff (n-r) (kernel (P b))) *
        X^(k+r) * C ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x b).coeff (k+r))) +
      (pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k b) *
        atXi ξ (markAt (lower (x b) k) n) := by
  have h := congrArg (atXi ξ) (full_path q b i hn)
  rw [mul_comm (kernel _),PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_add,map_sum,map_mul,map_sub,
    atXi_geom,atXi_geom,map_sub,atXi_geom,atXi_geom] at h
  refine h.trans (congrArg (· + _) (sum_congr rfl fun r _ => ?_))
  rw [tail_coeff,map_mul,map_mul,map_pow,atXi_X,atXi_C,← atXi_coeff,map_sub,atXi_geom,atXi_geom,
    Arow,Arow]
  ring

theorem initial_mark (ξ : ℚ) (i j : Fin m) :
    Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x j =
      pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k j+
      X^k*C ((Arow (fun _ => ξ) x i).coeff k-(Arow (fun _ => ξ) x j).coeff k) := by
  have h := row_formula q ξ j i q.distance
  simpa only [Nat.zero_add,Nat.add_zero,sum_range_one,Nat.sub_zero,kernel_zero,map_one,one_mul,coeff_sub,
    Disjoint.markAt_zero,mul_one,add_comm] using h

theorem gap_short (ξ : ℚ) (i : Fin m) :
    (newAt (fun _ => ξ) x y k δ i).natDegree < δ := by
  have hx := arrival_order q (q.left_mem i)
  have hy := arrival_order q (q.right_mem i)
  rw [newAt,map_sub,read_sub (hx.trans hy.symm)]
  exact (natDegree_sub_le ..).trans_lt (max_lt
    ((readAt_deg ..).trans_lt ((underneath k δ (x i)).P_degree.trans_eq hx))
    ((readAt_deg ..).trans_lt ((underneath k δ (y i)).P_degree.trans_eq hy)))

theorem new_mark (ξ : ℚ) (i : Fin m) :
    Erow (fun _ => ξ) (a-k-δ) x i-Erow (fun _ => ξ) (a-k-δ) y i =
      pointAt (fun _ => ξ) x k i*newAt (fun _ => ξ) x y k δ i +
      X^(k+δ)*C ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) y i).coeff (k+δ)) := by
  have ho := (arrival_order q (q.left_mem i)).trans (arrival_order q (q.right_mem i)).symm
  have h := congrArg geom (q.reaches.unpaired i q.prior q.arrives)
  rw [map_sub,map_add,geom_layer,map_sub,map_sub,geom_plug _ ho,
    ← geom_sub ((q.left_order i).trans (q.right_order i).symm),← geom_sub ho,add_comm] at h
  have he := congrArg (atXi ξ) h
  rw [map_add,map_mul,map_mul,atXi_C,map_pow,atXi_X,← atXi_coeff] at he
  simp only [map_sub,atXi_geom] at he
  rw [mul_comm _ (X^_)] at he
  rw [newAt,map_sub];exact he

end StanleyM3.GeoRows
