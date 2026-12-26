module
public import StanleyM3.Obstruction.Leading
public import StanleyM3.HighCol.Affine

/-! The auxiliary costs separate the sixth and seventh layers.
Primality and the missing mixed mark replace a pole calculation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)
variable {g : Candidates} {d : ℕ → ℕ} {e : ℕ} {β : ℚ}

theorem line_prime (w : Window) (hβ : β ≠ 0) : Prime (line w β) := by
  apply HighCol.constant_prime (i := w.r) hβ
  simp [line,p,pderiv_X_of_ne w.kr.ne,pderiv_X_of_ne w.ra.ne.symm]

theorem line_fixed (w : Window) (β : ℚ) {F : R} (hh : pderiv (w.a-w.k) F = 0)
    (hd : line w β ∣ F) : F = 0 := by
  by_contra hn
  exact HighCol.missing_mark (line_z w β) (by rw [hh,map_zero]) (by rw [hh,map_zero]) hn hd

namespace Candidates.Run
variable (u : g.Run d)

theorem J_avoids (β : ℚ) (e : ℕ) (i : Fin g.m) (t : ℕ) (hn : u.J e i t ≠ 0) :
    ¬ line u.w β ∣ u.J e i t := by
  refine HighCol.missing_mark (line_z u.w β) ?_ ?_ hn
  · change pderiv g.z (pderiv g.z _) = 0
    rw [u.J_eq,pderiv_mul,scalar_pd,zero_mul,zero_add,pderiv_mul,scalar_pd,zero_mul,zero_add]
    have hh := g.khalf
    have he : pderiv g.z (pderiv g.z (diag g d i (u.q e+t))) = 0 :=
      Connected.pderiv_of_degree ((M3.pd_bound (diag_bound ..) _).trans_lt (by unfold z; omega))
    rw [he,mul_zero]
  change pderiv g.k (pderiv g.z _) = 0
  rw [u.J_eq,pderiv_mul,scalar_pd,zero_mul,zero_add,pderiv_mul,scalar_pd,zero_mul,zero_add,
    diag_mixed,mul_zero]

theorem probe_off (u : g.Run g.probeCost) (σ : Bool) (i j : Fin g.m) :
    (u.off 4 σ i j).coeff 1 = 0 := by
  rw [u.off_coeff,row,row,g.probe_five,g.probe_five,sub_zero,mul_zero]

theorem probe_z (u : g.Run g.probeCost) (σ : Bool) (i : Fin g.m) {t : ℕ}
    (ht : t = 6 ∨ t = 7) : pderiv g.z (u.D σ i t) = 0 := by
  rw [D,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [pderiv_mul,scalar_pd,zero_mul,zero_add,map_sub,
    Candidates.no_z_probe ht (g.order ..),Candidates.no_z_probe ht (g.order ..),sub_zero,mul_zero]

end Candidates.Run

namespace Leading
variable {u : g.Run g.probeCost} (h : Leading u 4 β)
include h

theorem probe_common (σ τ : Bool) (i j : Fin g.m) {t : ℕ} (ht : t < 4) :
    (u.F.eval (-u.A σ i)).coeff (u.t+t) = (u.F.eval (-u.A τ j)).coeff (u.t+t) := by
  have he := X_pow_dvd_iff.mp (u.F_increment σ τ i j (h.dvd ..)).dvd (u.t+t)
    (Nat.add_lt_add_left ht _)
  rwa [coeff_sub,sub_eq_zero] at he

omit h in
theorem probe_gap (σ : Bool) (i : Fin g.m) :
    (u.offProd 4 σ i).coeff 1 = 0 := product_gap (fun j _ => u.probe_off σ i j)

theorem probe_coeff (σ : Bool) (i : Fin g.m) {t : ℕ} (ht : t = 2 ∨ t = 3) :
    (u.offProd 4 σ i).coeff t = line u.w β ^ (g.n+1) * u.D σ i (4+t) := by
  have hr := product_next (j := t) (by omega)
    (.inr ⟨by omega,fun j _ => u.probe_off σ i j⟩) (h.off_zero σ i)
  rw [g.card_others] at hr
  simp only [u.off_coeff] at hr
  exact hr

theorem probe_J (i j : Fin g.m) : u.J 4 i 1 = u.J 4 j 1 := by
  have he := h.probe_common false false i j (t := 1) (by decide)
  rw [h.coefficient,h.coefficient,mul_1,mul_1,probe_gap,probe_gap,
    mul_zero,mul_zero,zero_add,zero_add,h.prod_zero,h.prod_zero,
    skipCost_coeff,skipCost_coeff] at he
  exact mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) he

theorem probe_two (σ : Bool) (i : Fin g.m) :
    (u.F.eval (-u.A σ i)).coeff (u.t+2) =
      (u.J 4 i 2 * line u.w β + u.J 4 i 0 * u.D σ i 6) * line u.w β ^ (g.n+1) := by
  rw [h.coefficient,mul_2,h.prod_zero,probe_gap,h.probe_coeff _ _ (.inl rfl),
    skipCost_coeff,skipCost_coeff,skipCost_coeff,pow_succ _ (g.n+1)]
  unfold Candidates.Run.J
  ring

theorem probe_three (σ : Bool) (i : Fin g.m) :
    (u.F.eval (-u.A σ i)).coeff (u.t+3) =
      (u.J 4 i 3 * line u.w β + u.J 4 i 0 * u.D σ i 7 + u.J 4 i 1 * u.D σ i 6) *
        line u.w β ^ (g.n+1) := by
  rw [h.coefficient,mul_3,h.prod_zero,probe_gap,h.probe_coeff _ _ (.inr rfl),
    h.probe_coeff _ _ (.inl rfl),skipCost_coeff,skipCost_coeff,skipCost_coeff,skipCost_coeff,
    pow_succ _ (g.n+1)]
  unfold Candidates.Run.J
  ring

theorem probe_equal (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) {t : ℕ}
    (ht : t = 6 ∨ t = 7) (A B : R)
    (he : A * line u.w β + u.J 4 i 0 * u.D σ i t =
      B * line u.w β + u.J 4 j 0 * u.D τ j t) : u.D σ i t = u.D τ j t := by
  have hd : line u.w β ∣ u.J 4 i 0 * (u.D σ i t - u.D τ j t) := by
    refine ⟨B-A,?_⟩
    rw [← h.J_eq i j] at he
    linear_combination he
  have hg := ((line_prime u.w hβ).dvd_mul.mp hd).resolve_left
    (u.J_avoids β 4 i 0 (h.J_ne i))
  apply sub_eq_zero.mp
  apply line_fixed u.w β _ hg
  change pderiv g.z _ = 0
  rw [map_sub,u.probe_z _ _ ht,u.probe_z _ _ ht,sub_zero]

theorem probe_six (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) :
    u.D σ i 6 = u.D τ j 6 := by
  have he := h.probe_common σ τ i j (t := 2) (by decide)
  rw [h.probe_two,h.probe_two] at he
  exact h.probe_equal hβ σ τ i j (.inl rfl) _ _
    (mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) he)

theorem probe_seven (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) :
    u.D σ i 7 = u.D τ j 7 := by
  have he := h.probe_common σ τ i j (t := 3) (by decide)
  rw [h.probe_three,h.probe_three,h.probe_six hβ σ τ i j,h.probe_J i j] at he
  exact h.probe_equal hβ σ τ i j (.inr rfl) _ _
    (add_right_cancel (mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) he))

theorem probe_const (hβ : β ≠ 0) (σ τ : Bool) (i j : Fin g.m) {t : ℕ} (ht : t = 6 ∨ t = 7) :
    u.D σ i t = u.D τ j t := by
  rcases ht with rfl|rfl
  · exact h.probe_six hβ σ τ i j
  exact h.probe_seven hβ σ τ i j

end Leading


end StanleyM3.Obstruction
