module
public import StanleyM3.Many.Sampling
public import StanleyM3.Moments.Nodal
@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}

theorem Van.combine (h : Van n (p-q)) (h' : Van n (v-w)) : Van n (p*v-q*w) := by
  rw [show p*v-q*w=(p-q)*v+q*(v-w) by ring]
  exact (h.right _).add (h'.left _)

theorem Van.cancel_unit (h : Van n (p*q)) (hp : p.coeff 0 ≠ 0) : Van n q :=
  (Term.zero p).cancel hp (by rw [zero_add]; exact h)

theorem Van.nat {l : ℕ} (h : Van n (↑l * q)) (hl : 0 < l) : Van n q := by
  apply h.cancel_unit
  rw [← constantCoeff_apply,map_natCast]
  exact Nat.cast_ne_zero.mpr hl.ne'

theorem Van.scale_right (h : Van n p) (k : ℕ) : Van (n+k) (p*X^k) := by
  rw [add_comm,mul_comm];exact h.scale k

theorem Van.equal {ι : Type} {S : Finset ι} {a b : ι → T}
    (h : ∀ i ∈ S, Van n (a i-b i)) : Van n ((∑ i ∈ S,a i)-∑ i ∈ S,b i) := by
  rw [← sum_sub_distrib]
  exact .sum h

open Moments
variable {x y : Fin m → T}

theorem elem_low (h : ∀ j, j ≤ k → Van n ((rootsPoly x-rootsPoly y).coeff (m-j))) :
    Van n (elem x k-elem y k) := by
  by_cases hk : k ≤ m
  · have hh := h k le_rfl
    rw [coeff_sub,rootsPoly_coeff _ (Nat.sub_le ..),rootsPoly_coeff _ (Nat.sub_le ..),
      Nat.sub_sub_self hk,← mul_sub] at hh
    exact hh.cancel_unit (by simp [← constantCoeff_apply])
  rw [elem_vanish _ (by rw [Fintype.card_fin];omega),elem_vanish _ (by rw [Fintype.card_fin];omega),
    sub_zero]
  exact .zero _

theorem newton_error (hk : 0 < k) (h : ∀ j, j < k → Van n (elem x j-elem y j))
    (hp : ∀ j, j < k → Van n (power x j-power y j)) :
    Van n ((power x k-power y k)-(-1)^(k+1)*k*(elem x k-elem y k)) := by
  rw [newton_power x hk,newton_power y hk,mul_sub,show ∀ a b c d : T, a-b-(c-d)-(a-c) = -(b-d) from by intros; ring]
  apply Van.opp
  apply Van.equal
  intro a ha
  obtain ⟨ha,ht⟩ := mem_filter.mp ha
  have := mem_antidiagonal.mp ha
  obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp ht
  exact (Van.combine (by rw [← mul_sub];exact (h _ h₂).left _) (hp _ (by omega)))

theorem power_low (h : ∀ j, j ≤ k → Van n (elem x j-elem y j)) :
    Van n (power x k-power y k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k.eq_zero_or_pos with rfl|hk
    · rw [power_zero,power_zero,sub_self];exact .zero _
    have hh := newton_error hk (fun j hj => h j hj.le)
      (fun j hj => ih j hj (fun i hi => h i (hi.trans hj.le)))
    simpa only [sub_add_cancel] using hh.add ((h k le_rfl).left ((-1)^(k+1)*(k:T)))

end StanleyM3.Many
