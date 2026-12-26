module
public import StanleyM3.Many.Evaluation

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

theorem all_points {P : R[X]} (h : ∀ d, Van n (undye d P)) : X^n ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  apply MvPolynomial.funext
  intro d
  rw [map_zero,← coeff_map]
  exact (h d).at_zero hk

theorem van_at (σ : ℕ → T)
    (h : ∀ b : ℚ, Van n (assess (fun i => C (b ^ i)*σ i) F)) :
    X^n ∣ dye σ F :=
  all_points (fun d => by rw [undye_dye];exact h _)

theorem van_at_one (h : X^n ∣ dye σ F) : Van n (assess σ F) := by
  have hh := map_dvd (undye (fun _ => 1)) h
  rw [undye_dye] at hh
  simpa only [Van,undye_apply,Polynomial.map_pow,Polynomial.map_X,one_pow,map_one,one_mul] using hh

theorem extract (q : Pair a m s l h v v) (ht : t ∈ l) (σ : ℕ → T)
    (hf : X^n ∣ dye σ (subst a (-tailQ t) (core l h))) :
    X^n ∣ dye σ (core l h) := by
  have hz : layer ((dye σ (-tailQ t)).coeff 0) 0 ≠ 0 := by
    rw [(dye_graded σ).comm,show layer (-tailQ t) 0= -layer (tailQ t) 0 by simp [layer],tail_prefix (q.left t ht) _ q.pos,
      P_zero,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
    exact neg_ne_zero.mpr one_ne_zero
  have hv : X^n ∣ (transformed a l h v v (dye σ)).eval (dye σ (-tailQ t)) := by
    rw [transformed,cost_at_mark,M3.delta,← sub_mul,map_mul,map_mul]
    exact dvd_mul_of_dvd_left hf _
  have hh := dvd_eval (q.eval_dvd (dye_graded σ) hz hv) (dye σ (p a))
  rw [transformed,cost_full,M3.delta,← sub_mul,map_mul] at hh
  apply cancel_cost _ hh
  intro he
  have hw := (dye_graded σ).comm (forest v) 0 0
  rw [he,(forest_bound _).2,map_one,coeff_one,ite_eq_left rfl] at hw
  simp [layer] at hw

theorem recover (q : Pair a m s l h v v) (ht : t ∈ l) (σ : ℕ → T)
    (hf : ∀ b : ℚ, Van n (assess (fun i => C (b ^ i)*σ i) (subst a (-tailQ t) (core l h)))) :
    Van n (assess σ (core l h)) := van_at_one (extract q ht σ (van_at σ hf))

end StanleyM3.Many
