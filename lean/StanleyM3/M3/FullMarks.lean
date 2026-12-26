module
public import StanleyM3.M3.Selections

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)
open Connected (pderiv_forest)
variable {t : ℕ}

theorem sel_bound {f : RTree → R} (hf : ∀ x ∈ l, (wt (f x)).natDegree ≤ d) (t : ℕ) :
    (wt (sel f l t)).natDegree ≤ t*d := by
  induction l using Multiset.induction_on generalizing t with
  | empty =>
    rw [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one];split <;> simp
  | cons x l ih =>
    cases t with
    | zero => simp [sel_zero]
    | succ t =>
      have h := ih (fun y hy => hf y (by simp [hy]))
      rw [sel_cons,map_add,map_mul]
      apply natDegree_add_le_of_degree_le (h _)
      rw [Nat.succ_mul,add_comm]
      exact natDegree_mul_le.trans (Nat.add_le_add (hf _ (by simp)) (h t))

theorem Agree.cancel_smul (hi : i ≠ 0) (h : Agree n (i • F) (i • G)) : Agree n F G := by
  intro j hj
  have e := h j hj
  rw [layer_smul,layer_smul,nsmul_eq_mul,nsmul_eq_mul] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hi) e

theorem mix_forest (hu : ∀ x ∈ u, x.order < r) (hr : r ≤ a) (l : Multiset RTree) (j t : ℕ) :
    mix a r j t (forest l*forest u) = mix a r j t (forest l) * forest u := by
  rw [mul_comm,mix,pd_const_mul (pderiv_forest (show ∀ x ∈ u, x.order < a from
    fun x hx => (hu x hx).trans_le hr)),pd_const_mul (pderiv_forest hu),mul_comm]
  rfl

/-- No branch at the active size r hangs directly from the centroid. -/
def Clear (r : ℕ) (u v : Multiset RTree) := ∀ z ∈ u+v, z.order < r

variable (q : Pair a m s l h u v)
include q

omit q in
theorem Pair.mixed (hr : r ≤ a) (hc : Clear r u v) (j t : ℕ) :
    mix a r j t (delta l h u v) =
      mix a r j t (forest l) * forest u - mix a r j t (forest h) * forest v := by
  rw [delta,mix_sub,mix_forest (fun z hz => hc z (Multiset.mem_add.mpr (.inl hz))) hr,
    mix_forest (fun z hz => hc z (Multiset.mem_add.mpr (.inr hz))) hr]

theorem Pair.mixed_top (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r) (hj : j+t=m) :
    mix a r j t (delta l h u v) = (j.factorial*t.factorial) •
      (sel (slope r) l t * forest u - sel (slope r) h t * forest v) := by
  rw [Pair.mixed hr hc,mix_top q.left hh (hj.trans q.lenL.symm),
    mix_top q.right hh (hj.trans q.lenR.symm),smul_sub,smul_mul_assoc,smul_mul_assoc]

theorem Pair.mixed_over (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r) (hj : m < j+t) :
    mix a r j t (delta l h u v) = 0 := by
  rw [Pair.mixed hr hc,mix_over q.left hh (q.lenL.trans_lt hj),
    mix_over q.right hh (q.lenR.trans_lt hj),zero_mul,zero_mul,sub_self]

theorem Pair.sel_of_precision (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r)
    (hj : j+t=m) (he : u ≠ v) (ht : t*(a-r) < gap l h u v)
    (hp : Agree (t*(a-r)+1) (mix a r j t (delta l h u v)) 0) :
    sel (slope r) l t = sel (slope r) h t := by
  rw [q.mixed_top hr hc hh hj,smul_sub,agree_sub] at hp
  have he' := agree_sub.mp (q.gap_small he).2.1
  have h₀ := hp.cancel_smul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have h₁ := (h₀.trans ((Agree.refl _ _).mul (he'.symm.mono ht))).cancel (forest_start _)
  exact h₁.eq_of_bound
    (Nat.lt_succ_of_le (sel_bound (fun x hx => slope_bound (q.left x hx) r) t))
    (Nat.lt_succ_of_le (sel_bound (fun x hx => slope_bound (q.right x hx) r) t))

theorem Pair.mixed_gap (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r) (hj : j+t=m)
    (he : u ≠ v) (heq : sel (slope r) l t = sel (slope r) h t) :
    Agree (gap l h u v) (mix a r j t (delta l h u v)) 0 := by
  rw [q.mixed_top hr hc hh hj,heq,← mul_sub,nsmul_eq_mul]
  exact ((q.gap_small he).2.1.vanish_right _).vanish_right _


theorem Prepared.sel_small (hp : Prepared a r l h u v) (hr : r < a) (hs : r ≤ s)
    (hc : Clear r u v) (he : u ≠ v) (ht : t < m) :
    sel (slope r) l t = sel (slope r) h t := by
  obtain ⟨hle,hlt⟩ := q.room hp.layers
  have hh : a < 2*r := by omega
  induction t with
  | zero => rw [sel_zero,sel_zero]
  | succ t ih =>
    let j := m-(t+1)
    have ej : j+(t+1) = m := by unfold j;omega
    have h₀ := (Nat.mul_lt_mul_of_pos_right ht (show 0 < a-r by omega)).trans_le hle
    apply q.sel_of_precision hr.le hc hh ej he h₀
    have e : j*a+(t+1)*r+(t+1)*(a-r) = m*a := by
      rw [add_assoc,← Nat.left_distrib,Nat.add_sub_of_le hr.le,← Nat.add_mul,ej]
    apply hp.mix_prefix q hr hh (by omega) (q.mixed_over hr.le hc hh (by omega))
    intro _
    exact (q.mixed_gap hr.le hc hh (show j+1+t=m by omega) he (ih (by omega))).mono h₀

end StanleyM3.M3
