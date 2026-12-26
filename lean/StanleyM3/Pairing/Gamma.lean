module
public import StanleyM3.M3.Global
public import StanleyM3.M3.Cost
public import StanleyM3.Path.Main

/-! In case γ the upper type at the first failing position is common.
The marked slope then differs by exactly the label difference, so unequal
smaller forests would pass this very position. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

def label (k : ℕ) (x : RTree) : R := layer x.P k

theorem upper_through (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) : CommonUpper (l+h) k := by
  intro j hj hp
  rcases hj.eq_or_lt with e|e
  · rw [e]; exact hu
  exact hf.before.upper j (by omega) hp

theorem slope_difference (p : Pair a m s l h u v) (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    slope (a-k) y - slope (a-k) x = label k y - label k x := by
  have hs := hf.before.upper.same hy hx ((p.maximal y hy).trans (p.maximal x hx).symm)
  have he := hs.first_eq hf.positive (hf.half.trans_eq (p.maximal y hy).symm)
    (fun i hi => hf.prefix i hi y hy x hx)
  rw [E_eq (p.maximal y hy),E_eq (p.maximal x hx),extra_eq (hu y hy x hx),sub_self,add_zero] at he
  exact he

theorem gamma_regular (p : Pair a m s l h u v) (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) : Regular (a-k) l h := by
  intro x hx y hy
  rw [← agree_sub,slope_difference p hf hu (Multiset.mem_add.mpr (.inl hx))
    (Multiset.mem_add.mpr (.inr hy))]
  have hl := p.row_min hx hy hf.prefix
  rcases hl.eq_or_lt with e|e
  · rw [← e,agree_sub]
    exact fun i hi => (upper_low y hi).trans (upper_low x hi).symm
  have h₀ := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun he =>
    p.separate hx hy (P_injective he.symm)))
  have he : label k y = label k x := agree_sub.mp h₀.1 k e
  rw [he,sub_self]
  exact Agree.refl _ _

theorem smaller_eq (p : Pair a m s l h u v) (hf : Failure a (l+h) k)
    (hu : Common (l+h) (fun x => code x k)) : u = v := by
  by_contra hne
  have hk := hf.positive
  have ha := hf.half
  have hm := hf.before.marks
  rw [Nat.sub_add_cancel hk] at hm
  have hp := p.prepared hf.prefix hm
  have h₁ := hp.pass p (by omega) hne (.inr (.inr (gamma_regular p hf hu)))
  exact hf.now (h₁.marked k (by omega))

structure Gamma (a m s k : ℕ) (l h u : Multiset RTree) : Prop extends Pair a m s l h u u where
  failure : Failure a (l+h) k
  common : Common (l+h) (fun x => code x k)

namespace Gamma
variable (g : Gamma a m s k l h u)
include g

theorem upper : CommonUpper (l+h) k := upper_through g.failure g.common

theorem varying : ¬ Common (l+h) (label k) := g.failure.gamma g.maximal g.common

theorem positive : 0 < k := g.failure.positive

theorem narrow : m*k < a := (g.room g.failure.prefix).1.trans_lt g.gap_lt

theorem short : 2*k < a := g.failure.half

theorem common_slope :
    ∃ B : R, ∀ z ∈ l+h, slope (a-k) z = B + label k z := by
  obtain ⟨w,hw⟩ := g.exists_left
  have hw' : w ∈ l+h := Multiset.mem_add.mpr (.inl hw)
  refine ⟨slope (a-k) w - label k w,fun z hz => ?_⟩
  have he := slope_difference g.toPair g.failure g.common hw' hz
  linear_combination he

theorem original : Agree ((m-1)*a+s+1) (forest l) (forest h) :=
  (g.cancel rfl).2

theorem labels_ne (hx : x ∈ l) (hy : y ∈ h) (he : label k x ≠ label k y) :
    rho x y = k := by
  apply le_antisymm _ (g.row_min hx hy g.failure.prefix)
  by_contra! h
  have h₀ := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun hh =>
    g.separate hx hy (P_injective hh.symm)))
  exact he (agree_sub.mp h₀.1 k h).symm

end Gamma
end StanleyM3.Pairing

