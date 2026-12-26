module
public import StanleyM3.M3.ShortRows

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem bound_sum {f : RTree → R} (hl : ∀ x ∈ l, (wt (f x)).natDegree ≤ d) :
    (wt (l.map f).sum).natDegree ≤ d := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add]
    exact natDegree_add_le_of_degree_le (hl _ (by simp)) (ih fun z hz => hl _ (by simp [hz]))

theorem sel_from_square {f : RTree → R} (h₁ : (l.map f).sum = (h.map f).sum)
    (h₂ : (l.map fun x => f x^2).sum = (h.map fun x => f x^2).sum) :
    sel f l 2 = sel f h 2 := by
  apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
  rw [sel_two,sel_two,h₁,h₂]

variable (q : Pair a m s l h u v) (hp : Prepared a r l h u v) (hr : r < a) (hc : Clear r u v)
include q hp hr hc
theorem Prepared.first_sym :
    sel (slope r) l 1 = sel (slope r) h 1 := by
  obtain ⟨_,hlt⟩ := q.room hp.layers
  have hm := q.three
  have h₂ := Nat.mul_le_mul_right a (show 2 ≤ m-1 by omega)
  have e := (precision (a-r+1)).linear_sum q hp hc hr (by omega) (by omega) (by omega)
  rw [sel_one,sel_one]
  exact e.eq_of_bound
    (Nat.lt_succ_of_le (bound_sum (fun x hx => slope_bound (q.left x hx) r)))
    (Nat.lt_succ_of_le (bound_sum (fun x hx => slope_bound (q.right x hx) r)))

theorem Prepared.second_sym_large (he : u ≠ v) (hm : 4 ≤ m) :
    sel (slope r) l 2 = sel (slope r) h 2 := by
  obtain ⟨hle,hlt⟩ := q.room hp.layers
  have h₂ := Nat.mul_le_mul_right a (show 3 ≤ m-1 by omega)
  have hd := Nat.mul_le_mul_right (a-r) hm
  have hs := (q.gap_small he).1
  have hv := (precision (2*(a-r)+1)).quadratic_sum q hp hc hr (by omega) (by omega) le_rfl
  have h₁ := hp.first_sym q hr hc
  rw [sel_one,sel_one] at h₁
  refine sel_from_square h₁ (hv.eq_of_bound ?_ ?_)
  · refine Nat.lt_succ_of_le (bound_sum ?_)
    intro x hx
    rw [map_pow,natDegree_pow,two_mul]
    have := slope_bound (q.left x hx) r;omega
  refine Nat.lt_succ_of_le (bound_sum ?_)
  intro x hx
  rw [map_pow,natDegree_pow,two_mul]
  have := slope_bound (q.right x hx) r;omega

theorem Prepared.second_sym (he : u ≠ v) (hs : r ≤ s ∨ 4 ≤ m) :
    sel (slope r) l 2 = sel (slope r) h 2 := by
  rcases hs with hs|hm
  · exact hp.sel_small q hr hs hc he q.three
  exact hp.second_sym_large q hr hc he hm

end StanleyM3.M3
