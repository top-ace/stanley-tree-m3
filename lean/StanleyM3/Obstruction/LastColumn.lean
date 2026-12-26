module
public import StanleyM3.Obstruction.LastRatio
public import StanleyM3.Obstruction.LastWeights
public import StanleyM3.Obstruction.PairDegree
public import StanleyM3.Obstruction.PairMoments
public import StanleyM3.Obstruction.Leading

/-! The last varying column is common to corresponding labels.
Both moments are compared in the original two-free-mark window. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (alpha)
variable {g : Candidates} {A β γ : ℚ}

theorem Skew.two_impossible (h : Skew g A β γ) (hβ : β ≠ 0) : False := by
  obtain ⟨u⟩ := g.run g.last_free
  have ht := h.full u
  obtain ⟨c,hc,hs⟩ := u.pair_pure ht (by have := g.three; omega) (h.second hβ)
  have hm := g.n_add
  rw [show g.m-2=g.n+1 by omega] at hs
  have hd : ((atPair u.w u.S).coeff 2).natDegree ≤ g.n+1 := by
    rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hb := u.pair_book ht 2 (u.heavy 2) (hd.trans (Nat.le_succ _))
  refine last_two_impossible hb u.bound_two hc hs (u.pair_degree ht 0 (g.n+1) (by omega) hd) ?_
  have he := u.pair_ratio ht 0 (g.n+1) (by omega)
  rw [show 0+2=2 by rfl,hs,coeff_C_mul_X_pow,ite_eq_left rfl] at he
  change ((g.n:ℚ)+2) * (((atPair u.w u.Tdot).coeff 2).coeff (g.n+1)) = -c
  push_cast at he
  linear_combination he/2

theorem Skew.three_impossible (h : Skew g A 0 γ) : False := by
  obtain ⟨u⟩ := g.run g.last_free
  have ht := h.full u
  obtain ⟨c,hc,hs⟩ := u.pair_pure ht g.three h.third
  have hd : ((atPair u.w u.S).coeff 3).natDegree ≤ g.n := by
    rw [hs]; exact natDegree_C_mul_X_pow_le _ _
  have hb := u.pair_book ht 3 (u.heavy 3) (hd.trans (Nat.le_add_right _ 2))
  refine last_three_impossible hb (u.bound_three h).1 (u.bound_three h).2 hc hs
    (u.pair_degree ht 1 g.n (by omega) hd) ?_
  have he := u.pair_ratio ht 1 g.n (by omega)
  rw [show 1+2=3 by rfl,hs,coeff_C_mul_X_pow,ite_eq_left rfl] at he
  change ((g.n:ℚ)+2) * (((atPair u.w u.Tdot).coeff 3).coeff (g.m-3)) = -3*c
  push_cast at he
  linear_combination he/2

theorem Skew.impossible (h : Skew g A β γ) : False := by
  by_cases hb : β = 0
  · subst β; exact h.three_impossible
  exact h.two_impossible hb

theorem Candidates.gamma_zero (g : Candidates)
    (he : ∀ i, g.leftLast i = A + β*g.b i + γ*alpha g.b i ∧
      g.rightLast i = A + β*g.b i - γ*alpha g.b i)
    (hp : γ ≠ 0 → ∃ Q : ℚ[X], Q.natDegree ≤ 2 ∧ ∀ i, Q.eval (g.b i) = alpha g.b i ^ 2) :
    γ = 0 := by
  by_contra hn
  obtain ⟨Q,hQ,hv⟩ := hp hn
  exact Skew.impossible (g := g) (A := A) (β := β) (γ := γ)
    ⟨hn,he,Q,g.three,g.b_inj,hQ,hv⟩

/-- Lemma lastcol, including the stronger packing bound if ε = 1. -/
theorem Candidates.lastcol (g : Candidates) :
    ∃ β, Aligned g β ∧ β ≠ 0 ∧ (g.m-1)*g.r < g.a ∧
    ((∀ i, Path.number (g.x i) g.z = 1) → (g.m-1)*g.r < g.z) := by
  obtain ⟨A,β,γ,he,hp⟩ := g.paired.affine g.r
  have hh := g.gamma_zero he hp
  rw [hh] at he
  simp only [zero_mul,add_zero,sub_zero] at he
  exact ⟨β,⟨A,he⟩,g.limits.affine_bound g.paired g.cmp.toPair he⟩

end StanleyM3.Obstruction
