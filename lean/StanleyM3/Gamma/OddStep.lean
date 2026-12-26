module
public import StanleyM3.Gamma.ThreeMoments

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {t : Fin m → Fr} {U V A' B' : Fin m → R}

def plus (U V : Fin m → R) (i : Fin m) := U i+V i
def minus (U V : Fin m → R) (i : Fin m) := U i-V i
def times (U V : Fin m → R) (i : Fin m) := U i*V i

/-- An array of products of r+1 active entries. Symmetric coefficients
have degree at most r+1. Antisymmetric coefficients have one factor
alpha, and the residual degree is at most r. -/
structure Parity (t : Fin m → Fr) (q k r : ℕ) (U V : Fin m → R) : Prop where
  left : ∀ i, Agree ((r+1)*(k+1)) (U i) 0
  right : ∀ i, Agree ((r+1)*(k+1)) (V i) 0
  low : ∀ i, Agree (q+r*(k+1)) (minus U V i) 0
  even : ∀ i ≤ (r+2)*k, Span t (r+1) (entries (plus U V) i)
  odd : ∀ i ≤ q+(r+1)*k, (i < q+(r+1)*k ∨ 0 < r) → Twisted t r (entries (minus U V) i)

theorem tw_convolution (hv : ∀ v, Agree a (V v) 0) (hu : ∀ v, Agree b (U v) 0)
    (hx : ∀ i j, i+j=n → b ≤ i → a ≤ j →
        Twisted t d (fun v => entries U i v * entries V j v)) :
    Twisted t d (entries (times U V) n) := by
  apply twist_prod
  intro i j he
  by_cases h : i < b
  · simp only [entries,entry_zero (hu _) h,zero_mul];exact Twisted.zero ..
  by_cases h' : j < a
  · simp only [entries,entry_zero (hv _) h',mul_zero];exact Twisted.zero ..
  exact hx i j he (by omega) (by omega)

theorem ev_convolution (hv : ∀ v, Agree a (V v) 0) (hu : ∀ v, Agree b (U v) 0)
    (hx : ∀ i j, i+j=n → b ≤ i → a ≤ j →
        Span t d (fun v => entries U i v * entries V j v)) :
    Span t d (entries (times U V) n) := by
  apply span_prod
  intro i j he
  by_cases h : i < b
  · simp only [entries,entry_zero (hu _) h,zero_mul];exact Span.constant ..
  by_cases h' : j < a
  · simp only [entries,entry_zero (hv _) h',mul_zero];exact Span.constant ..
  exact hx i j he (by omega) (by omega)

theorem halve {F G A : R} (h : 2*F=G+A) (n : ℕ) :
    entry n F = (2:Fr)⁻¹ * (entry n G+entry n A) := by
  rw [← entry_add,← h]
  have he := entry_nat n 2 F
  norm_num at he
  rw [he,inv_mul_cancel_left₀ (by norm_num : (2:Fr) ≠ 0)]

namespace Parity
variable (p : Parity t q k 0 U V) (p' : Parity t q k r A' B')
include p p'

theorem mixed_odd (hn : n ≤ q+(r+2)*k) :
    Twisted t (r+1) (entries (minus (times U A') (times V B')) n) := by
  have hs (i) : Agree (k+1) (plus U V i) 0 :=
    (p.left i).vanish_add (p.right i) |>.mono (by simp)
  have hv (i) : Agree ((r+1)*(k+1)) (plus A' B' i) 0 := (p'.left i).vanish_add (p'.right i)
  have p'₁ : Twisted t (r+1) (entries (times (minus U V) (plus A' B')) n) := by
    apply tw_convolution hv p.low
    intro i j he hi hj
    simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul,zero_mul,add_zero] at hn hi hj
    have ht := (p.odd i (by simp;omega) (.inl (by simp;omega))).mul
      (p'.even j (by rw [Nat.add_mul];omega))
    rwa [zero_add] at ht
  have p'₂ : Twisted t (r+1) (entries (times (plus U V) (minus A' B')) n) := by
    apply tw_convolution p'.low hs
    intro i j he hi hj
    rw [Nat.add_mul] at hn
    rw [Nat.mul_add,mul_one] at hj
    have ht := (p.even i (by simp;omega)).twist
      (p'.odd j (by rw [Nat.succ_mul];omega) (.inl (by rw [Nat.succ_mul];omega)))
    rw [zero_add,add_comm] at ht
    exact ht
  have hv' := (p'₁.add p'₂).scale (2:Fr)⁻¹
  have eq : entries (minus (times U A') (times V B')) n =
      fun i => (2:Fr)⁻¹ * (entries (times (minus U V) (plus A' B')) n i +
        entries (times (plus U V) (minus A' B')) n i) := by
    funext i
    apply halve
    unfold times plus minus
    ring
  rw [eq];exact hv'

theorem mixed_even (hq : k < q) (ht : 2*q ≤ 3*k → Span t 2 (fun i => (alpha t i)^2))
    (hn : n ≤ (r+1+2)*k) :
    Span t (r+1+1) (entries (plus (times U A') (times V B')) n) := by
  have hs (i) : Agree (k+1) (plus U V i) 0 :=
    (p.left i).vanish_add (p.right i) |>.mono (by simp)
  have hv (i) : Agree ((r+1)*(k+1)) (plus A' B' i) 0 := (p'.left i).vanish_add (p'.right i)
  have h₁ : Span t (r+1+1) (entries (times (minus U V) (minus A' B')) n) := by
    apply ev_convolution p'.low p.low
    intro i j he hi hj
    simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul,zero_mul,add_zero] at hn hi hj
    have hw := (p.odd i (by simp;omega) (.inl (by simp;omega))).square
        (p'.odd j (by rw [Nat.succ_mul];omega) (.inl (by rw [Nat.succ_mul];omega))) (ht (by omega))
    rwa [show 2+(0+r)=r+1+1 by omega] at hw
  have h₂ : Span t (r+1+1) (entries (times (plus U V) (plus A' B')) n) := by
    apply ev_convolution hv hs
    intro i j he hi hj
    simp only [Nat.add_mul,Nat.mul_add,mul_one,one_mul] at hn hj
    have hw := (p.even i (by simp;omega)).mul (p'.even j (by rw [Nat.add_mul];omega))
    rwa [show 0+1+(r+1)=r+1+1 by omega] at hw
  have eq : entries (plus (times U A') (times V B')) n =
      fun i => (2:Fr)⁻¹ * (entries (times (minus U V) (minus A' B')) n i +
        entries (times (plus U V) (plus A' B')) n i) := by
    funext i
    apply halve
    unfold times plus minus
    ring
  rw [eq];exact (h₁.add h₂).scale (2:Fr)⁻¹

theorem step (hq : k < q) (ht : 2*q ≤ 3*k → Span t 2 (fun i => (alpha t i)^2)) :
    Parity t q k (r+1) (times U A') (times V B') := by
  refine ⟨?_,?_,?_,fun _ hn => p.mixed_even p' hq ht hn, fun _ hn _ => p.mixed_odd p' hn⟩
  · intro i
    rw [Nat.succ_mul,add_comm]
    exact ((p.left i).vanish_mul (p'.left i)).mono (by simp)
  · intro i
    rw [Nat.succ_mul,add_comm]
    exact ((p.right i).vanish_mul (p'.right i)).mono (by simp)
  intro i
  have he : minus (times U A') (times V B') i =
      minus U V i * A' i + V i * minus A' B' i := by unfold minus times;ring
  rw [he]
  apply Agree.vanish_add
  · exact ((p.low i).vanish_mul (p'.left i)).mono (by simp)
  · exact ((p.right i).vanish_mul (p'.low i)).mono (by rw [Nat.succ_mul];simp;omega)

end Parity

end StanleyM3.Gamma
