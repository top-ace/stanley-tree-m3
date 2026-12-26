module
public import StanleyM3.M3.DeriveRoot

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_forest)

def delta (l h u v : Multiset RTree) : R := forest l*forest u - forest h*forest v
def col (a : ℕ) (l h u v : Multiset RTree) (j : ℕ) : R := (mark a (delta l h u v)).coeff j

theorem Pair.degree (q : Pair a m s l h u v) :
    (mark a (delta l h u v)).natDegree ≤ m := by
  rw [delta,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((marked_degree q.left q.smallL).trans_eq q.lenL)
    ((marked_degree q.right q.smallR).trans_eq q.lenR))

theorem Pair.col_low (q : Pair a m s l h u v) (j : ℕ) :
    Agree ((m-1)*a+s+1 - a*j) (col a l h u v j) 0 := by
  have e := (agree_sub.mpr q.interval).marked a j
  rw [map_zero,coeff_zero] at e
  exact e

theorem Pair.col_high (q : Pair a m s l h u v) (hi : m*a+s < i+a*j) :
    layer (col a l h u v j) i = 0 := by
  apply coeff_bound _ hi
  rw [delta,← forest_add,← forest_add,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((forest_bound _).1.trans_eq q.size) ((forest_bound _).1.trans_eq q.swap.size))

theorem Pair.col_top (q : Pair a m s l h u v) :
    col a l h u v m = forest u - forest v := by
  have h₁ := marked_top q.left
  have h₂ := marked_top q.right
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [col,delta,map_sub,coeff_sub,marked_product q.smallL,marked_product q.smallR,h₁,h₂,
    one_mul,one_mul]

theorem Pair.col_second (q : Pair a m s l h u v) :
    col a l h u v (m-1) = (l.map tailQ).sum * forest u - (h.map tailQ).sum * forest v := by
  have hm := q.three
  have h₁ := marked_second q.left (by rw [q.lenL];omega)
  have h₂ := marked_second q.right (by rw [q.lenR];omega)
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [col,delta,map_sub,coeff_sub,marked_product q.smallL,marked_product q.smallR,h₁,h₂]

theorem Pair.gap_small (q : Pair a m s l h u v) (he : u ≠ v) :
    gap l h u v < s ∧ Starts (gap l h u v) (forest u - forest v) := by
  unfold gap discrepancy
  rw [ite_eq_right he]
  exact ⟨(q.small_first he).2.1,starts (sub_ne_zero.mpr (q.small_first he).1)⟩

theorem Pair.col_gap (q : Pair a m s l h u v) (he : u ≠ v) (hj : j ≤ m) :
    Agree (gap l h u v) (col a l h u v j) 0 := by
  rcases hj.eq_or_lt with e|e
  · rw [e,q.col_top];exact (q.gap_small he).2.1
  have := (q.gap_small he).1
  have h₁ := Nat.mul_le_mul_left a (show j ≤ m-1 by omega)
  rw [mul_comm a (m-1)] at h₁
  exact (q.col_low j).mono (by omega)

theorem Pair.col_deriv (q : Pair a m s l h u v) (hj : j < m-1) (hr : r ≤ a) :
    Agree (s+1) (pderiv r (col a l h u v j)) 0 := by
  have e := (q.col_low j).pd r
  rw [map_zero] at e
  have hh := Nat.mul_le_mul_left a hj
  rw [mul_comm a (m-1),Nat.mul_succ] at hh
  exact e.mono (by omega)

theorem Pair.at_a (q : Pair a m s l h u v) :
    layer (node (l+u)).P a = layer (node (h+v)).P a := by
  rw [P_node,P_node,forest_add,forest_add]
  have := q.three
  have : a ≤ (m-1)*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ m-1 by omega)
  exact q.interval a (by omega)

theorem Comparison.tail_deriv (q : Comparison a m s c l h u v) (hr : c < r) (hr' : r < a) :
    pderiv r (l.map tailQ).sum = pderiv r (h.map tailQ).sum := by
  have h₁ : ∀ x ∈ l+h, ∀ y ∈ x.children, y.order < r :=
    fun x hx y hy => (q.child x hx y hy).trans_lt hr
  have h₂ : ∀ x ∈ u+v, x.order < r := fun x hx => (q.small x hx).trans_lt hr
  rw [deriv_smaller q.left (fun x hx => h₁ x (by simp [hx])) hr',
    deriv_smaller q.right (fun x hx => h₁ x (by simp [hx])) hr']
  exact Connected.high_sum_U q.maximal h₁ h₂ q.at_a

theorem Comparison.col_tangent (q : Comparison a m s c l h u v) (he : u ≠ v)
    (hd : 0 < d) (hc : c < a-d) (hj : j ≤ m) :
    Agree (gap l h u v+1) (pderiv (a-d) (col a l h u v j)) 0 := by
  have h₁ : ∀ x ∈ u, x.order < a-d :=
    fun x hx => (q.small x (by simp [hx])).trans_lt hc
  have h₂ : ∀ x ∈ v, x.order < a-d :=
    fun x hx => (q.small x (by simp [hx])).trans_lt hc
  rcases hj.eq_or_lt with e|e
  · rw [e,q.col_top,map_sub,pderiv_forest h₁,pderiv_forest h₂,sub_self]
    exact Agree.refl _ _
  by_cases hh : j = m-1
  · rw [hh,q.col_second,map_sub,pderiv_mul,pderiv_mul,pderiv_forest h₁,pderiv_forest h₂,
      mul_zero,mul_zero,add_zero,add_zero,q.tail_deriv hc (by omega),← mul_sub]
    have hp : Agree 1 (pderiv (a-d) (h.map tailQ).sum) 0 := by
      rw [map_multiset_sum,Multiset.map_map]
      suffices ∀ t : Multiset RTree, (∀ x ∈ t, x ∈ h) →
          Agree 1 (t.map (pderiv (a-d) ∘ tailQ)).sum 0 from this _ fun _ hx => hx
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp only [Multiset.map_zero,Multiset.sum_zero]; exact Agree.refl _ _
      | cons x t ih =>
        have hx := ht x (by simp)
        rw [Multiset.map_cons,Multiset.sum_cons,Function.comp_apply,tail_mark (q.right _ hx) hd
          (by omega) (fun z hz => (q.child x (by simp [hx]) z hz).trans_lt hc)]
        exact (agree_zero.mpr fun i hi => layer_pure_zero (layer_pure x.P d)
          (show i ≠ d by omega)).vanish_add (ih fun y hy => ht y (by simp [hy]))
    rw [mul_comm]
    exact (q.gap_small he).2.1.vanish_mul hp
  exact (q.col_deriv (j:=j) (by omega) (Nat.sub_le a d)).mono (Nat.succ_le_succ
    (q.gap_small he).1.le)

end StanleyM3.M3
