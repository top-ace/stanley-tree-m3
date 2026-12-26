module
public import StanleyM3.M3.BookEval

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {d : ℕ → ℕ} {w ε η : ℕ}

theorem nonzero_cost (d : ℕ → ℕ) (h : F ≠ 0) : cost d F ≠ 0 :=
  fun e => h (by rw [← Pairing.cost_eval d F,e,eval_zero])

theorem cost_unit (d : ℕ → ℕ) (l : Multiset RTree) :
    (cost d (forest l)).coeff 0 ≠ 0 := by
  intro e
  have h := cost_constant d (forest_bound l).2
  rw [e] at h
  simp [layer] at h

theorem Pair.cost_first (q : Pair a m s l h u v) (hd : Free a k d)
    (hv : ∀ x ∈ l+h, part d 0 (tailQ x) = origin a k ε) :
    ∃ w, 0 < w ∧ X^w ∣ cost d (delta l h u v) ∧
      subst a (-origin a k ε) (part d w (delta l h u v)) ≠ 0 := by
  have he : transformed a l h u v (cost d) ≠ 0 := by
    intro e
    apply nonzero_cost d (sub_ne_zero.mpr q.distinct)
    change cost d (delta l h u v) = 0
    rw [← cost_full _ a,show (mark a (delta l h u v)).map _ = 0 from e,eval_zero]
  obtain ⟨w,hw,hw'⟩ := q.inject_graded (cost_graded d) he
  have hx (y) (hy : y ∈ l+h) : (cost d (tailQ y)).coeff 0 = origin a k ε := hv y hy
  have hpos : 0 < w := by
    obtain ⟨x,hx'⟩ := q.exists_left
    have hv' : ∀ y ∈ h, X^1 ∣ cost d (tailQ y-tailQ x) := by
      intro y hy
      rw [pow_one,X_dvd_iff,map_sub,coeff_sub,hx _ (by simp [hy]),hx _ (by simp [hx']),sub_self]
    by_contra! bad
    have h₀ := dvd_eval (q.cost_delta d hx' hv') (-1)
    exact hw' (X_pow_dvd_iff.mp h₀ w (by rw [mul_one];have := q.three;omega))
  refine ⟨w,hpos,?_,?_⟩
  · rw [← cost_full (cost d) a]
    exact dvd_eval hw _
  rw [← part_evaluation hd.x (show cost d (-origin a k ε) = C (-origin a k ε) by
    rw [map_neg,hd.fixed_origin,map_neg])]
  have hz : layer ((C (-origin a k ε)).coeff 0) 0 ≠ 0 := by
    rw [coeff_C_zero,layer,map_neg,coeff_neg,neg_ne_zero]
    exact (origin_zero (by have := hd.half;omega : k < a) ε).trans_ne one_ne_zero
  apply q.eval_nonzero (cost_graded d) hz (fun j n hn => X_pow_dvd_iff.mp (hw j) n hn)
  by_contra! all
  apply hw'
  rw [eval_eq_sum_range,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [poly_edge (X_pow_dvd_iff.mp (hw i)),all i,zero_mul]

theorem delta_core (l h u v : Multiset RTree) :
    delta l h u v = core l h * forest u + (forest u-forest v) * forest h := by
  unfold delta core; ring

theorem Pair.cost_parts (q : Pair a m s l h u v) (hx : d a=0)
    (hh : X^w ∣ cost d (delta l h u v)) :
    X^w ∣ cost d (forest u - forest v) ∧ X^w ∣ cost d (core l h) := by
  have hs := (cost_fit hx _).mp hh m
  change X^w ∣ cost d (col a l h u v m) at hs
  rw [q.col_top] at hs
  refine ⟨hs,cancel_cost (cost_unit d u) ?_⟩
  rw [delta_core,map_add,map_mul,map_mul] at hh
  exact (dvd_add_left (dvd_mul_of_dvd_left hs _)).mp hh

theorem part_of_dvd (h : X^w ∣ cost d F) (G : R) :
    part d w (F*G) = part d w F * part d 0 G := by
  rw [part,map_mul,poly_edge (X_pow_dvd_iff.mp h)];rfl

theorem Pair.raw_equation (q : Pair a m s l h u v) (hd : Free a k d)
    (hv : ∀ x ∈ l+h, part d 0 (tailQ x) = origin a k ε)
    (hs : X^w ∣ cost d (forest u-forest v)) (hb : X^w ∣ cost d (core l h)) :
    part d w (delta l h u v) = part d 0 (forest u) * part d w (core l h) +
      part d w (forest u-forest v)*(p a+origin a k ε)^m := by
  rw [delta_core,show ∀ F G, part d w (F+G) = part d w F+part d w G by simp [part],
    part_of_dvd hb,part_of_dvd hs,hd.large_forest q.right
      (fun x hx => hv x (by simp [hx])),q.lenR,mul_comm (part d w (core l h))]

end StanleyM3.M3
