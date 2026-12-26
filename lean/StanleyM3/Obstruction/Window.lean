module
public import StanleyM3.Obstruction.Truncate

/-! A bookkeeping window for one fixed nonfree monomial. In the notation
of the paper m = n+3, N = n+2. Indices (d,i) mean x^(d−i) z^i. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset

structure Window where
  n : ℕ
  a : ℕ
  k : ℕ
  r : ℕ
  s : ℕ
  s₀ : ℕ
  ε : Bool
  η : Bool
  pos : 0 < k
  kr : k < r
  ra : r < a-k
  sa : s < a
  s₀s : s₀ ≤ s
  extra : η = true → a-k ≤ s

variable {K : Type*} [Field K] {w : Window} {W d i : ℕ} {S T : K[X]}

def Window.allowed (w : Window) (W d i : ℕ) : Prop :=
  w.a * (w.n+2) + w.s + w.k*i < W + w.a*d ∧
    W + w.a*d ≤ w.a*(w.n+3) + w.s₀ + w.k*i ∧
    (w.η = true → W + w.a*d ≤ w.a*(w.n+2) + w.s + w.k + w.k*i)

def Window.weightBit (w : Window) : K[X] := if w.η then X else 1

def collected (w : Window) (A : ℕ → ℕ → K) : K[X] :=
  ∑ d ∈ range (w.n+3), piece w.ε d (A d)

def collectedDx (w : Window) (A : ℕ → ℕ → K) : K[X] :=
  ∑ d ∈ range (w.n+3), pieceDx w.ε d (A d)

/-- Bookkeeping after the degree-m part has been removed. T denotes
the evaluation of the x derivative, not the original bivariate polynomial. -/
structure Book (w : Window) (W : ℕ) (S T : K[X]) : Prop where
  low : W ≤ w.s → ∃ c : K, S = C c * w.weightBit^(w.n+2) ∧
    T = -((w.n+3:ℕ) : K[X]) * C c * w.weightBit^(w.n+1)
  high : w.s < W → ∃ A : ℕ → ℕ → K,
    (∀ d ≤ w.n+2, ∀ i ≤ d, A d i ≠ 0 → w.allowed W d i) ∧
    S = collected w A ∧ T = collectedDx w A

theorem Window.allowed.degree (h : w.allowed W d i) (hW : W < 2*w.a) : w.n+1 ≤ d := by
  by_contra! hd
  have he := Nat.mul_le_mul_left w.a (show d ≤ w.n by omega)
  have hh := h.1
  rw [Nat.mul_add,Nat.mul_comm _ 2] at hh
  omega

theorem Window.allowed.lower (h : w.allowed W (w.n+1) i) :
    w.a + w.s + w.k*i < W := by
  have hh := h.1
  rw [show w.n+2=w.n+1+1 by rfl,Nat.mul_succ] at hh
  omega

theorem Window.allowed.upper (h : w.allowed W (w.n+2) i) :
    W ≤ w.a + w.s₀ + w.k*i := by
  have hh := h.2.1
  rw [show w.n+3=w.n+2+1 by rfl,Nat.mul_succ w.a (w.n+2)] at hh
  omega

theorem Window.allowed.single (hη : w.η = true) (h : w.allowed W (w.n+2) i) :
    w.s + w.k*i < W ∧ W ≤ w.s + w.k*(i+1) := by
  have hl := h.1
  have hu := h.2.2 hη
  rw [Nat.mul_succ]
  omega

theorem piece_zero {ε : Bool} {A : ℕ → K} (h : ∀ i ≤ d, A i = 0) :
    piece ε d A = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [term,h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,zero_mul,zero_mul]

theorem pieceDx_zero {ε : Bool} {A : ℕ → K} (h : ∀ i ≤ d, A i = 0) :
    pieceDx ε d A = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [termDx,h i (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,zero_mul,zero_mul,zero_mul]

theorem last_two {f : ℕ → K[X]} {n : ℕ} (h : ∀ d < n+1, f d = 0) :
    ∑ d ∈ range (n+3), f d = f (n+1) + f (n+2) := by
  rw [sum_range_succ,sum_range_succ,sum_eq_zero (fun d hd => h d (mem_range.mp hd)),zero_add]

/-- The lower part satisfies the stronger bound with s in place of s₀. -/
theorem Book.reduce (h : Book w W S T) (hs : w.s < W) (ha : W < 2*w.a) :
    ∃ L H : ℕ → K, (∀ i ≤ w.n+1, L i ≠ 0 → w.allowed W (w.n+1) i) ∧
      (∀ i ≤ w.n+2, H i ≠ 0 → w.allowed W (w.n+2) i) ∧
      S = piece w.ε (w.n+1) L + piece w.ε (w.n+2) H ∧
      T = pieceDx w.ε (w.n+1) L + pieceDx w.ε (w.n+2) H := by
  obtain ⟨A,hA,hS,hT⟩ := h.high hs
  have hz (d) (hd : d < w.n+1) (i) (hi : i ≤ d) : A d i = 0 :=
    by_contra fun he => hd.not_ge ((hA d (by omega) i hi he).degree ha)
  exact ⟨_,_,hA (w.n+1) (by omega),hA (w.n+2) le_rfl,
    hS.trans (last_two (fun d hd => piece_zero (hz d hd))),
    hT.trans (last_two (fun d hd => pieceDx_zero (hz d hd)))⟩

theorem Book.twoDegrees (h : Book w W S T) (hs : w.s < W) (ha : W < 2*w.a) :
    TwoDegrees w.ε w.n (w.a+w.s₀) w.k W S T := by
  obtain ⟨L,H,hL,hH,hS,hT⟩ := h.reduce hs ha
  refine ⟨L,H,?_,fun i hi h => (hH i hi h).upper,hS,hT⟩
  intro i hi he
  have := (hL i hi he).lower
  have := w.s₀s
  omega

theorem Book.only_upper (h : Book w W S T) (hs : w.s < W) (ha : W ≤ w.a+w.s) :
    ∃ H : ℕ → K, (∀ i ≤ w.n+2, H i ≠ 0 → w.allowed W (w.n+2) i) ∧
      S = piece w.ε (w.n+2) H := by
  obtain ⟨L,H,hL,hH,hS,_⟩ := h.reduce hs (by have := w.sa; omega)
  have hz : ∀ i ≤ w.n+1, L i = 0 := by
    intro i hi
    by_contra hn
    have := (hL i hi hn).lower
    omega
  exact ⟨H,hH,by rw [hS,piece_zero hz,zero_add]⟩

theorem Book.single (h : Book w W S T) (hη : w.η = true)
    (hs : w.s < W) (ha : W ≤ w.a+w.s) (hn : S ≠ 0) :
    ∃ i ≤ w.n+2, ∃ c : K, c ≠ 0 ∧ S = term w.ε (w.n+2) i c := by
  obtain ⟨H,hH,hS⟩ := h.only_upper hs ha
  obtain ⟨i,hi,he⟩ : ∃ i ≤ w.n+2, H i ≠ 0 := by
    by_contra! hh
    exact hn (hS.trans (piece_zero hh))
  refine ⟨i,hi,H i,he,?_⟩
  rw [hS,piece,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  intro j hj hne
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hz : H j = 0 := by
    by_contra hh
    obtain ⟨h₁,h₂⟩ := (hH i hi he).single hη
    obtain ⟨h₃,h₄⟩ := (hH j hj' hh).single hη
    rcases lt_or_gt_of_ne hne with he'|he'
    · have : w.k*(j+1) ≤ w.k*i := Nat.mul_le_mul_left w.k he'
      omega
    have : w.k*(i+1) ≤ w.k*j := Nat.mul_le_mul_left w.k he'
    omega
  rw [term,hz,map_zero,zero_mul,zero_mul]

end StanleyM3.Obstruction
