module
public import StanleyM3.Obstruction.Translate

/-! Newton's identity at the first unmatched elementary function.
The omitted products are evaluated by finite descending recurrence. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (power elem rootsPoly rootsPoly_coeff powers_of_constant)
variable {m : ℕ} {x y : Fin m → R} {s : R}

theorem top_power (hm : 0 < m) (he : rootsPoly x - rootsPoly y = C s) :
    power x m - power y m = -(m:R)*s := by
  have hh := congrArg (fun f : R[X] => f.coeff 0) he
  simp only [coeff_sub,rootsPoly_coeff _ (Nat.zero_le _),Nat.sub_zero,coeff_C_zero] at hh
  have hs : (∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m,
      (-1:R)^a.1 * elem x a.1 * power x a.2) =
      ∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m, (-1:R)^a.1 * elem y a.1 * power y a.2 := by
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    have hp := mem_antidiagonal.mp ha
    obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp hk
    have ht : elem x a.1 = elem y a.1 :=
      Moments.elem_of_power (fun k hk => powers_of_constant he (hk.trans_lt h₂))
    rw [ht,powers_of_constant he (show a.2 < m by omega)]
  rw [Moments.newton_power x hm,Moments.newton_power y hm,hs,sub_sub_sub_cancel_right,
    pow_succ,← hh]
  ring

namespace Candidates
variable (g : Candidates)

def roots (σ : Bool) (i : Fin g.m) : R := -g.f σ i

theorem P_eq (σ : Bool) : g.P σ = rootsPoly (g.roots σ) := by
  apply Polynomial.funext
  intro x
  rw [g.Peval,Moments.eval_rootsPoly]
  exact prod_congr rfl (fun _ _ => by rw [roots,sub_neg_eq_add,add_comm])

theorem P_top (σ : Bool) : (g.P σ).coeff g.m = 1 := by
  rw [g.P_eq,rootsPoly_coeff _ le_rfl,Nat.sub_self,Moments.elem_zero,pow_zero,one_mul]

theorem omit_mul (σ : Bool) (i : Fin g.m) :
    (X-C (g.roots σ i)) * g.omitAt σ i = g.P σ := by
  rw [roots,map_neg,sub_neg_eq_add]
  exact mul_prod_erase univ (fun j => X+C (g.f σ j)) (mem_univ i)

theorem omit_step (σ : Bool) (i : Fin g.m) (j : ℕ) :
    (g.omitAt σ i).coeff j =
      (g.P σ).coeff (j+1) + g.roots σ i * (g.omitAt σ i).coeff (j+1) := by
  rw [← g.omit_mul σ i,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_add_cancel]

theorem omit_top (σ : Bool) (i : Fin g.m) : (g.omitAt σ i).coeff g.m = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have he : g.omitAt σ i = Lagrange.nodal (g.others i) (g.roots σ) := by
    simp only [omitAt,Lagrange.nodal,roots,map_neg,sub_neg_eq_add]
  rw [he,Lagrange.natDegree_nodal,g.card_others]
  have := g.n_add
  omega

variable (B : Bool → Fin g.m → R)

def moment (σ : Bool) (n : ℕ) := ∑ i, B σ i * (g.roots σ i)^n
def momentDiff (n : ℕ) := g.moment B false n - g.moment B true n
def tailMoment (σ : Bool) (d j : ℕ) :=
  ∑ i, B σ i * (g.roots σ i)^j * (g.omitAt σ i).coeff d

theorem tail_step (σ : Bool) (d j : ℕ) :
    g.tailMoment B σ d j =
      g.moment B σ j * (g.P σ).coeff (d+1) + g.tailMoment B σ (d+1) (j+1) := by
  rw [tailMoment,moment,tailMoment,sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [g.omit_step σ i d,mul_add,pow_succ]; ring)

theorem tail_zero (σ : Bool) (j : ℕ) : g.tailMoment B σ g.m j = 0 := by
  simp only [tailMoment,g.omit_top,mul_zero,sum_const_zero]

theorem weighted_eq :
    g.weighted B = g.tailMoment B false 1 0 - g.tailMoment B true 1 0 := by
  simp only [weighted,W,tailMoment,pow_zero,mul_one]

end Candidates

namespace Candidates.Run
variable {g : Candidates} {u : g.Run g.lastCost}

theorem commonPower (ht : u.t = g.m) {j : ℕ} (hj : j < g.m) :
    power (g.roots false) j = power (g.roots true) j := by
  have he := matched ht
  rw [g.P_eq,g.P_eq] at he
  exact powers_of_constant he hj

theorem topPower (ht : u.t = g.m) :
    power (g.roots false) g.m - power (g.roots true) g.m = -(g.m:R)*u.S := by
  have he := matched ht
  rw [g.P_eq,g.P_eq] at he
  exact top_power (by have := g.three; omega) he

theorem commonCoeff (ht : u.t = g.m) (j : ℕ) :
    (g.P false).coeff (j+1) = (g.P true).coeff (j+1) := by
  have he := congrArg (fun f : R[X] => f.coeff (j+1)) (matched ht)
  simpa only [coeff_sub,coeff_C,ite_eq_right (Nat.succ_ne_zero j),sub_eq_zero] using he

theorem reduce_moments (ht : u.t = g.m) {B : Bool → Fin g.m → R}
    (hb : ∀ j < g.n+1, g.momentDiff B j = 0) : g.weighted B = g.momentDiff B (g.n+1) := by
  have hs (j : ℕ) (hj : j ≤ g.n+1) :
      g.weighted B = g.tailMoment B false (j+1) j - g.tailMoment B true (j+1) j := by
    induction j with
    | zero => exact g.weighted_eq B
    | succ j ih =>
      have hm := sub_eq_zero.mp (hb j hj)
      rw [ih (by omega),g.tail_step _ false (j+1),g.tail_step _ true (j+1),hm,
        commonCoeff ht,add_sub_add_left_eq_sub]
  rw [hs (g.n+1) le_rfl,g.tail_step,g.tail_step _ true (g.n+1+1),g.n_add,
    g.tail_zero,g.tail_zero,g.P_top,g.P_top,mul_one,mul_one,add_zero,add_zero]
  rfl

end Candidates.Run
end StanleyM3.Obstruction
