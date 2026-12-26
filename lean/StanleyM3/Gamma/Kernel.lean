module
public import StanleyM3.Gamma.Rejoin

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f : RTree → R} {m : ℕ} {x y : Fin m → RTree}

def kernel (k : ℕ) (x : Fin m → RTree) (t : Fin m) :=
  ∏ j ∈ univ.erase t, (C (label k (x j))+X)
def weights (k : ℕ) (x : Fin m → RTree) (i : ℕ) (t : Fin m) := (kernel k x t).coeff i

def contraction (x y : Fin m → RTree) (W : Fin m → R) (f : RTree → R) :=
  ∑ i, (f (y i)-f (x i))*W i

def projection (k : ℕ) (x y : Fin m → RTree) (f : RTree → R) :=
  ∑ i, C (f (y i)-f (x i)) * kernel k x i

theorem projection_coeff (k : ℕ) (x y : Fin m → RTree) (f : RTree → R) (i : ℕ) :
    (projection k x y f).coeff i = contraction x y (weights k x i) f := by
  simp only [projection,finsetSum_coeff,coeff_C_mul,contraction,weights]

theorem kernel_pencil (k : ℕ) (x : Fin m → RTree) (t : Fin m) :
    kernel k x t = linProd (label k) (fun _ => 1) ((univ.erase t).val.map x) := by
  simp only [kernel,linProd,Multiset.map_map,Function.comp_def,map_one,mul_one]
  rfl

theorem weight_purity (k : ℕ) (x : Fin m → RTree) (i : ℕ) (t : Fin m) :
    Pure ((m-1-i)*k) (weights k x i t) := by
  let L := (univ.erase t).val.map x
  have hl : L.card=m-1 := by simp [L]
  rw [weights,kernel_pencil]
  by_cases hi : i ≤ L.card
  · rw [lin_sel _ _ hi,hl]
    have hh := sel_peak (l:=L) (f:=label k) (L:=k) (fun x _ => degree_label k x) (m-1-i)
    have he : (fun z => layer (label k z) k) = label k :=
      funext fun z => layer_pure_eq (layer_pure ..)
    rw [he] at hh
    exact hh ▸ layer_pure (sel (label k) L (m-1-i)) ((m-1-i)*k)
  rw [coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (lt_of_not_ge hi))]
  simp [Pure]

theorem projection_eval {l h u : Multiset RTree} {g : Data a m s k l h u}
    (p : Matching g x y) (f : RTree → R) (D : R) :
    (projection k x y f).eval D = -markOne l h (fun z => label k z + D) f := by
  rw [projection,eval_finsetSum,markOne_sum p,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [eval_mul,eval_C,kernel,eval_prod,eval_add,eval_X,p.same]
  ring

theorem project_agree {l h u : Multiset RTree} {g : Data a m s k l h u}
    (p : Matching g x y) (hv : ∀ z : ℚ, Agree n (markOne l h (fun t => label k t+scalar z) f) 0)
    (i : ℕ) : Agree n (contraction x y (weights k x i) f) 0 := by
  rw [← projection_coeff,← coeff_zero (n:=i)]
  apply agree_coeff
  intro z
  rw [projection_eval p,eval_zero]
  exact (hv z).vanish_neg

theorem project_constant (hh : ∀ i, 0 < i → contraction x y (weights k x i) f = 0) :
    projection k x y f = C ((projection k x y f).coeff 0) := by
  ext i : 2
  by_cases hi : i = 0
  · rw [hi,coeff_C_zero]
  rw [coeff_C,ite_eq_right hi,projection_coeff,hh i (Nat.pos_of_ne_zero hi)]

theorem project_at (x y : Fin m → RTree) (f : RTree → R) (k : ℕ) (t : Fin m) :
    (projection k x y f).eval (-label k (x t)) = (f (y t)-f (x t))*discr x k t := by
  simp only [projection,eval_finsetSum,eval_mul,eval_C,kernel,eval_prod,eval_add,eval_X,
    ← sub_eq_add_neg]
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rfl
  intro i _ hi
  rw [prod_eq_zero (mem_erase.mpr ⟨hi.symm,mem_univ _⟩) (sub_self _),mul_zero]

end StanleyM3.Gamma
