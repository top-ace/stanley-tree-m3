module
public import StanleyM3.Many.Dilation

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

def Arow (τ : ℕ → ℚ) (x : Fin m → RTree) (i : Fin m) := readAt τ (x i).Q
def Erow (τ : ℕ → ℚ) (r : ℕ) (x : Fin m → RTree) (i : Fin m) :=
  readAt τ (M3.slope r (x i))

structure Chart (a m s r b : ℕ) (l h v : Multiset RTree) (x y : Fin m → RTree) : Prop
    extends Pair a m s l h v v, Marks a r b where
  alignL : univ.val.map x=l
  alignR : univ.val.map y=h
  same : ∀ i, M3.slope r (y i)=M3.slope r (x i)

theorem forest_rows (h : univ.val.map x=l) (σ : ℕ → T) :
    assess σ (forest l)=∏ i, assess σ (x i).Q := by
  rw [forest,← h,map_multiset_prod,Multiset.map_map,Multiset.map_map];rfl

theorem code_value (p : Marks a r b) (ho : ∀ i,(x i).order=a)
    (h : univ.val.map x=l) (τ : ℕ → ℚ) (w z v : T) :
    assess (perturb (base τ) a r b w z v) (forest l) =
      pencil (Arow τ x) (Erow τ r x) (Erow τ b x) w z v := by
  rw [forest_rows h,pencil]
  refine prod_congr rfl fun i _ => ?_
  rw [p.form (ho i),base_eval,base_eval,base_eval];rfl

variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.left_order (i : Fin m) : (x i).order=a :=
  q.left _ (by rw [← q.alignL];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))

theorem Chart.right_order (i : Fin m) : (y i).order=a :=
  q.right _ (by rw [← q.alignR];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))

theorem Chart.same_row (τ : ℕ → ℚ) : Erow τ r y = Erow τ r x :=
  funext fun i => congrArg (readAt τ) (q.same i)

theorem Chart.eval (τ : ℕ → ℚ) (w z v' : T) :
    assess (perturb (base τ) a r b w z v') (core l h) =
      spread (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y) w z v' := by
  rw [core,map_sub,code_value q.toMarks q.left_order q.alignL,
    code_value q.toMarks q.right_order q.alignR,q.same_row,spread]

theorem Chart.at_root (σ : ℕ → T) (i : Fin m) :
    assess σ (subst a (-tailQ (x i)) (core l h)) =
      -(∏ j, (assess σ (y j).Q-assess σ (x i).Q)) := by
  have hx : x i ∈ l := by rw [← q.alignL];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i))
  rw [core,map_sub,true_root hx (q.left_order i),zero_sub,map_neg,other_product q.right,
    map_multiset_prod,← q.alignR,Multiset.map_map,Multiset.map_map]
  change -(∏ j, assess σ (tailQ (y j)-tailQ (x i)))=_
  refine congrArg Neg.neg (prod_congr rfl fun j _ => ?_)
  rw [tailQ,tailQ,q.left_order,q.right_order,sub_sub_sub_cancel_right,map_sub]

end StanleyM3.Many
