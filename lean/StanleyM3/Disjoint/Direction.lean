module
public import StanleyM3.Disjoint.Rigidity

/-! Lift a simple reduced direction by annihilating one exact linear
factor. The powers of t are removed using the full row contact. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}
open Obstruction (skipCost skipCost_coeff skipCost_restore)

def cut (n : ℕ) (x y : Path2) : Path2 :=
  (skipCost n (y.1-x.1),skipCost n (y.2-x.2))

def red (A B : Fin m → Path2) (δ : Fin m → Fin m → ℕ) (i j : Fin m) :=
  cut (δ i j) (A i) (B j)

def wedge (x y : Path2) := x.1*y.2-x.2*y.1

theorem wedge_self (x : Path2) : wedge x x=0 := by unfold wedge;ring
theorem wedge_swap (x y : Path2) : wedge x y = -wedge y x := by unfold wedge;ring
theorem wedge_add (x y z : Path2) : wedge x (y+z) = wedge x y+wedge x z := by simp [wedge];ring
theorem wedge_sub (x y z : Path2) : wedge x (y-z) = wedge x y-wedge x z := by simp [wedge];ring
theorem wedge_zero (x y : Path2) :
    (wedge x y).coeff 0 = det (coord x 0) (coord y 0) := by
  rw [wedge,coeff_sub,Obstruction.mul_0,Obstruction.mul_0];rfl

theorem red_zero (i j : Fin m) : coord (red A₀ B₀ δ i j) 0 = diff A₀ B₀ δ i j := by
  rw [red,cut,coord,skipCost_coeff,skipCost_coeff,Nat.add_zero,coeff_sub,coeff_sub]
  rfl

theorem wedge_cut (h : Contact n x₀ y₀) (d : Path2) :
    wedge d (y₀-x₀) = X^n * wedge d (cut n x₀ y₀) := by
  obtain ⟨hu,hv⟩ := h.low.pair
  change d.1 * (y₀.2-x₀.2) - d.2 * (y₀.1-x₀.1) = _
  rw [wedge,cut]
  change _ = X^n * (d.1 * skipCost n (y₀.2-x₀.2) - d.2 * skipCost n (y₀.1-x₀.1))
  rw [mul_sub (X^n),mul_left_comm (X^n) d.1,mul_left_comm (X^n) d.2,skipCost_restore hv.symm,
    skipCost_restore hu.symm]

theorem Energy.wedge_positive (h : Energy N A₀ B₀) (d : Path2) :
    Positive N (wedge d ∘ A₀) (wedge d ∘ B₀) := by
  let L : Series × Series × Series := (-d.2.map C,d.1.map C,0)
  have he (x : Path2) : axisEval L x = (wedge d x).map C := by
    simp only [L,axisEval,wedge,Polynomial.map_sub,Polynomial.map_mul]
    ring
  apply SumClose.positive
  intro j hj
  have hp := h L j hj
  rw [Close] at hp
  simp only [Function.comp_apply,he,← Polynomial.map_pow,← Polynomial.map_sum,
    ← Polynomial.map_sub] at hp
  apply X_pow_dvd_iff.mpr
  intro k hk
  have hz := X_pow_dvd_iff.mp hp k hk
  rw [coeff_map] at hz
  exact C_injective (hz.trans (map_zero _).symm)

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem row_factor (i : Fin m) (d : Path2) :
    row (wedge d ∘ A₀) (wedge d ∘ B₀) i =
      X^l * ∏ j, -wedge d (red A₀ B₀ δ i j) := by
  rw [← g.row_sum i,← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib,row]
  refine prod_congr rfl fun j _ => ?_
  rw [Function.comp_apply,Function.comp_apply,← wedge_sub,← neg_sub (B₀ j) (A₀ i)]
  rw [show ∀ x, wedge d (-x) = -wedge d x by intro; simp [wedge];ring,wedge_cut (g.hit _ _)]
  rw [mul_neg]; rfl

theorem cross_project {p q : Fin m} (hc : Clean (diff A₀ B₀ δ)) (hn : N=l+n)
    (he : det (diff A₀ B₀ δ i j) (diff A₀ B₀ δ p q) = 0) :
    X^n ∣ wedge (red A₀ B₀ δ i j) (B₀ q-A₀ p) := by
  let d := red A₀ B₀ δ i j
  let F (a b : Fin m) := -wedge d (red A₀ B₀ δ a b)
  have hz : ∏ k, F i k = 0 := prod_eq_zero (mem_univ j) (by unfold F d;rw [wedge_self,neg_zero])
  have ht := (g.power.wedge_positive d).rows p i
  rw [g.row_factor,g.row_factor] at ht
  change Close _ (X^l * ∏ k, F p k) (X^l * ∏ k, F i k) at ht
  rw [hz,mul_zero,Close,sub_zero,hn,pow_add] at ht
  have hh := (mul_dvd_mul_iff_left (pow_ne_zero l X_ne_zero)).mp ht
  let Z := ∏ k ∈ univ.erase q, F p k
  have hZ : Z.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,show Z = _ from rfl,eval_prod]
    refine prod_ne_zero_iff.mpr fun k hk => ?_
    unfold F d
    rw [← coeff_zero_eq_eval_zero,coeff_neg,neg_ne_zero,wedge_zero,
      red_zero,red_zero]
    exact fun ht => hc p k q (mem_erase.mp hk).1 (trans (g.nonzero i j) ht he)
  have hu : Close n (Z * F p q) (Z * 0) := by
    rw [Close,mul_zero,sub_zero,mul_comm]
    rwa [← mul_prod_erase _ _ (mem_univ q)] at hh
  have hv := hu.cancel hZ
  unfold F at hv
  rw [Close,sub_zero,dvd_neg] at hv
  rw [wedge_cut (g.hit p q)]
  exact dvd_mul_of_dvd_right hv _

end Frame
end StanleyM3.Disjoint.Plot
