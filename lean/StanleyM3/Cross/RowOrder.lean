module
public import StanleyM3.Cross.Alignment

/-! Restoring the original cost strictly increases every opposite row:
the paired contact stays unchanged and every other one increases. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

theorem at_finset {α : Type} (s : Finset α) {f : α → R[X]} {d : α → ℕ} {g : α → R}
    (h : ∀ i ∈ s, At (f i) (d i) (g i)) :
    At (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem pd_finset {α : Type} (s : Finset α) {f : α → R} {r : ℕ}
    (h : ∀ i ∈ s, pderiv r (f i) = 0) : pderiv r (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,pderiv_mul,h _ (mem_insert_self ..),
      ih (fun j hj => h j (mem_insert_of_mem hj)),zero_mul,mul_zero,add_zero]

theorem pure_finset {α : Type} (s : Finset α) {f : α → R} {d : α → ℕ}
    (h : ∀ i ∈ s, Pure (d i) (f i)) : Pure (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Pure]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [Pure,map_mul,h i (mem_insert_self ..),hs,map_mul,pow_add]
    ring

def rowSum (k : ℕ) (x : Fin m → RTree) (i : Fin m) :=
  ∑ j ∈ univ.erase i, contact k (x i) (x j)

def rowLead (k : ℕ) (x y : Fin m → RTree) (i : Fin m) : R :=
  -(∏ j, principal k (x i) (y j))

theorem Aligned.contact (p₀ : Aligned k l h x y) (i j : Fin m) :
    contact k (x i) (y j) = contact k (x i) (x j) := by rw [Cross.contact,p₀.same];rfl

theorem Aligned.cross_prod (p₀ : Aligned k l h x y) (f : RTree → R[X]) (i : Fin m) :
    cross f h (x i) = ∏ j, (f (y j)-f (x i)) := by
  rw [cross,← p₀.right,Multiset.map_map];rfl

theorem Aligned.rank_sum (p₀ : Aligned k l h x y) (i : Fin m) :
    (∑ j, rank k (x i) (y j)) = rho (x i) (y i) + rowSum k x i := by
  rw [← add_sum_erase _ _ (mem_univ i),rank,ite_eq_left (p₀.same i),rowSum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [rank,ite_eq_right (p₀.off (mem_erase.mp hj).1),p₀.contact]

variable (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
include q p₀

theorem sum_original (i : Fin m) : ∑ j, rho (x i) (y j) = gap l h u v := by
  rw [← q.row_sum (p₀.mem_left i),← p₀.right,Multiset.map_map]; rfl

theorem row_at (i : Fin m) :
    At (cross (line a k) h (x i)) (∑ j, rank k (x i) (y j))
      ((∏ j, multiplier a k (x i) (y j)) * ∏ j, principal k (x i) (y j)) := by
  rw [p₀.cross_prod,← prod_mul_distrib]
  exact at_finset _ fun j _ => q.factor (p₀.mem_left i) (p₀.mem_right j)

theorem lead_ne (i : Fin m) : rowLead k x y i ≠ 0 :=
  neg_ne_zero.mpr (prod_ne_zero_iff.mpr fun j _ => q.principal_ne (p₀.mem_left i) (p₀.mem_right j))

theorem lead_pd (i : Fin m) : pderiv (a-k) (rowLead k x y i) = 0 := by
  rw [rowLead,map_neg,pd_finset _ (fun j _ => q.principal_pd (p₀.mem_left i)
    (p₀.mem_right j)),neg_zero]

theorem row_weight (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    ∑ j, rank k (x i) (y j) = w := by
  apply Eq.trans _ ((q.rows b).1.order _ (p₀.mem_left i))
  exact ((row_at q p₀ i).order (mul_ne_zero
    (prod_ne_zero_iff.mpr (fun j _ => multiplier_ne _ _ _ _))
    (neg_ne_zero.mp (lead_ne q p₀ i)))).symm

theorem row_sum (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    rho (x i) (y i) + rowSum k x i = w :=
  (p₀.rank_sum i).symm.trans (row_weight q p₀ b i)

theorem row_bounds (i : Fin m) :
    rowSum k x i ≤ (m-1)*(k-1) ∧ (m-1)*k + rho (x i) (y i) ≤ gap l h u v := by
  have hb : (univ.erase i).card = m-1 := by simp
  constructor
  · calc
      _ ≤ ∑ _j ∈ univ.erase i, (k-1) := by
        apply sum_le_sum
        intro j hj
        have h := q.contact_lt (x:=x i) (y:=x j) (by simp [p₀.mem_left i])
          (by simp [p₀.mem_left j]) (p₀.unique.ne (mem_erase.mp hj).1)
        omega
      _ = _ := by rw [sum_const,hb,smul_eq_mul]
  rw [← sum_original q p₀ i,← sum_erase_add _ _ (mem_univ i)]
  exact Nat.add_le_add_right (by
    rw [← hb,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => q.row_min (p₀.mem_left i) (p₀.mem_right j) q.failure.prefix) _

theorem gap_strict (b : Book a m s k l h u v (rate a k) w 1 0) : w < gap l h u v := by
  have hm := q.three
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨hr,hg⟩ := row_bounds q p₀ i
  have hk := q.positive
  have hh := row_sum q p₀ b i
  have ht := Nat.mul_lt_mul_of_pos_left (show k-1 < k by omega) (show 0 < m-1 by omega)
  omega

theorem lead_pure (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    Pure w (rowLead k x y i) := by
  have hh : ∀ j, Pure (rank k (x i) (y j)) (principal k (x i) (y j)) := by
    intro j
    rw [rank,principal]
    split
    · exact layer_pure _ _
    rw [gamma,gamma,← layer_sub]
    exact layer_pure _ _
  have he := pure_finset univ (f := fun j => principal k (x i) (y j)) (d:=fun j =>
    rank k (x i) (y j)) (fun j _ => hh j)
  rw [row_weight q p₀ b i] at he
  rw [rowLead,Pure,map_neg,he,map_neg]; ring

end StanleyM3.Cross
