module
public import StanleyM3.M3.FreeTerms

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem kept_total (u v : Multiset RTree) : total (kept u v) ≤ total u := by
  unfold kept;split <;> simp

theorem Pair.same_total (q : Pair a m s l h u v) :
    total (kept u v) = total (kept v u) := by
  by_cases e : u=v
  · rw [e]
  rw [kept,kept,ite_eq_right e,ite_eq_right (Ne.symm e),q.totL,q.totR]

theorem part_mul_zero (d : ℕ → ℕ) (F G : R) :
    part d 0 (F*G) = part d 0 F * part d 0 G := by
  rw [part,map_mul,poly_edge (fun _ h => (Nat.not_lt_zero _ h).elim)];rfl

theorem Free.large_forest (hd : Free a k d) (ha : ∀ x ∈ l, x.order = a)
    (h : ∀ x ∈ l, part d 0 (tailQ x) = origin a k ε) :
    part d 0 (forest l) = (p a+origin a k ε)^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [part]
  | cons x l ih =>
    have hx := Multiset.mem_cons_self x l
    have he : x.Q = p a + tailQ x := by rw [tailQ,ha x hx,add_comm,sub_add_cancel]
    rw [forest_cons,part_mul_zero,ih (fun y hy => ha y (by simp [hy])) (fun y hy => h y (by simp [hy])),
      Multiset.card_cons,pow_succ',he,← h x hx]
    simp only [part,map_add,coeff_add,cost_p,hd.x,pow_zero,mul_one,coeff_C_zero]

theorem Free.small (hd : Free a k d) (hs : total u < a) :
    part d 0 (forest u) = origin a k (Path.number (node u) (a-k)) := by
  have h := (forest_bound u).1.trans_lt hs
  rw [hd.affine h.le (Connected.pderiv_of_degree h),← P_node,
    Centroid.constant_P,Centroid.single_deriv,Path.number_coeff]
  simp [origin]

theorem Free.bit (hd : Free a k d) (hs : total u < a) :
    Path.number (node u) (a-k) ≤ 1 :=
  Path.at_most_one (by have := hd.half; rw [order_node];omega)

theorem Free.higher (_hd : Free a k d) (hη : Path.number (node u) (a-k) ≠ 0) :
    a-k ≤ total u := by
  have h := Path.packing (node u) (a-k)
  rw [order_node] at h
  have h₀ := Nat.mul_le_mul_right (a-k) (Nat.pos_of_ne_zero hη)
  rw [Nat.one_mul] at h₀;omega

theorem subcost (d : ℕ → ℕ) (F G : R) : part d w (F-G) = part d w F-part d w G := by
  simp [part]

theorem part_interval (d : ℕ → ℕ) (w : ℕ) (hh : Agree n F 0) : Agree n (part d w F) 0 := by
  apply agree_zero.mpr
  intro i hi
  rw [part,(cost_graded d).comm,layers_agree hh hi,map_zero,coeff_zero]

theorem part_upper (d : ℕ → ℕ) (w : ℕ) (hh : (wt F).natDegree ≤ n) :
    (wt (part d w F)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change layer _ _ = _
  rw [part,(cost_graded d).comm,show layer F i = 0 from coeff_eq_zero_of_natDegree_lt
    (hh.trans_lt hi),map_zero,coeff_zero]

theorem Pair.focus_low (q : Pair a m s l h u v) :
    Agree ((m-1)*a+s+1) (focus l h u v) 0 := by
  by_cases e : u=v
  · simpa [focus,delta,kept,e] using agree_sub.mpr (q.cancel e).2
  rw [focus,kept,kept,ite_eq_right e,ite_eq_right (Ne.symm e)]
  exact agree_sub.mpr q.interval

theorem Pair.focus_high (q : Pair a m s l h u v) :
    (wt (focus l h u v)).natDegree ≤ m*a+total (kept u v) := by
  rw [focus,delta,← forest_add,← forest_add,map_sub]
  refine (natDegree_sub_le ..).trans (max_le ((forest_bound _).1.trans ?_)
    ((forest_bound _).1.trans ?_))
  · rw [total_add,total_equal q.left,q.lenL]
  rw [total_add,total_equal q.right,q.lenR,q.same_total]

theorem Pair.minor_high (q : Pair a m s l h u v) : (wt (minor u v)).natDegree ≤ s := by
  rw [minor,map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((forest_bound _).1.trans ((kept_total _ _).trans_eq q.totL))
    ((forest_bound _).1.trans ((kept_total _ _).trans_eq q.totR)))

end StanleyM3.M3
