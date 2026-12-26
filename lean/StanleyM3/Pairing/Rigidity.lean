module
public import StanleyM3.Pairing.RootProfile

/-! Two vanishing elementary functions force all opposite slope
differences to vanish. The argument clears the denominators and uses
the sum-of-squares identity over the original polynomial ring. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

def energy (f g : RTree → R) (l : Multiset RTree) :=
  ((linProd f g l).coeff 1)^2 - 2 * product f l * (linProd f g l).coeff 2

theorem energy_cons (f g : RTree → R) (x : RTree) (l : Multiset RTree) :
    energy f g (x ::ₘ l) = (g x * product f l)^2 + (f x)^2 * energy f g l := by
  rw [energy,energy,lin_coeff f g x l 0,lin_coeff f g x l 1,lin_zero,
    show product f (x ::ₘ l) = f x * product f l by simp [product]]
  ring

theorem energy_nonneg (f g : RTree → R) (l : Multiset RTree) (z : ℕ → ℚ) :
    0 ≤ MvPolynomial.eval z (energy f g l) := by
  induction l using Multiset.induction_on with
  | empty =>
    have hz : energy f g 0 = 0 := by
      rw [energy,linProd,Multiset.map_zero,Multiset.prod_zero,coeff_one,coeff_one]
      norm_num
    rw [hz,map_zero]
  | cons x l ih =>
    rw [energy_cons,map_add,map_mul (MvPolynomial.eval z) (_^2),map_pow,map_pow]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

theorem product_ne (hf : ∀ x ∈ l, f x ≠ 0) : product f l ≠ 0 := by
  rw [product,Ne,Multiset.prod_eq_zero_iff]
  intro he
  obtain ⟨z,hz,e⟩ := Multiset.mem_map.mp he
  exact hf z hz e

theorem energy_zero (hf : ∀ x ∈ l, f x ≠ 0) (he : energy f g l = 0) :
    ∀ x ∈ l, g x = 0 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    have hs := fun y hy => hf y (Multiset.mem_cons_of_mem hy)
    have hx := hf x (Multiset.mem_cons_self ..)
    rw [energy_cons] at he
    have hg : g x * product f l = 0 := by
      apply MvPolynomial.funext
      intro z
      have h := congrArg (MvPolynomial.eval z) he
      rw [map_add,map_mul (MvPolynomial.eval z) (_^2),map_pow,map_pow,map_zero] at h
      have h₁ := mul_nonneg (sq_nonneg (MvPolynomial.eval z (f x))) (energy_nonneg f g l z)
      rw [map_zero]
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    rw [hg,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    exact Multiset.forall_mem_cons.mpr
      ⟨(mul_eq_zero.mp hg).resolve_right (product_ne hs),
        ih hs ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx))⟩

theorem Probe.rigid (p : Probe a m s k L e l h u ε f g) (hu : Unmatched a m s k l h u)
    (h₁ : deltaAt k l h g 1 = 0) (h₂ : deltaAt k l h g 2 = 0) :
    Common (l+h) g := by
  apply p.cross_common
  intro x hx y hy
  rw [p.relative_delta hx,neg_eq_zero] at h₁ h₂
  have he : energy (relative (label k) x) (relative g x) h = 0 := by
    rw [energy,h₁,h₂,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  have hn (z) (hz : z ∈ h) : relative (label k) x z ≠ 0 :=
    sub_ne_zero.mpr (hu.disjoint hx hz).symm
  exact (sub_eq_zero.mp (energy_zero hn he y hy)).symm

theorem Here.varies (w : Here a m s k j b t l h u) :
    ¬ Common (l+h) (scaled (k-t) (upperLayer j t)) := by
  intro hc
  exact w.initialVaries (fun x hx y hy => mul_left_cancel₀ (shift_ne _) (hc x hx y hy))

theorem Here.few (w : Here a m s k j b t l h u) : m ≤ 4 := by
  by_contra! h
  exact w.varies (w.probe.rigid w.toUnmatched (w.delta_zero (q := 1) (by decide) (by omega))
    (w.delta_zero (q := 2) (by decide) (by omega)))

end StanleyM3.Pairing

