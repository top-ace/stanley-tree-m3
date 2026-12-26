module
public import StanleyM3.Gamma.Interpolation

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {K : Type} [Field K] {t : Fin m → K} {U V : ℕ → Fin m → K}

/-- Triangular moment inversion. This works equally for the value
recurrence and for its derivative. The coefficient multiplying the new
unknown is the first nonzero diagonal difference. -/
theorem solve_mean (ht : Function.Injective t)
    (hz : ∀ i < q, ∀ j, U i j = 0) (hv : ∀ i ≤ k, ∀ j, V i j = 0)
    (hp : ∃ c : K, c ≠ 0 ∧ ∀ j, U q j = alpha t j*c)
    (hu : ∀ i < q+k, ∃ c : K, ∀ j, U i j = alpha t j*c)
    (h : ∀ i ≤ n, ∀ r, r+1+1 < m →
      ∑ j, t j^r * (∑ p ∈ antidiagonal (q+i), U p.1 j*V p.2 j) = 0)
    (hn : n ≤ 2*k) : Span t 1 (V n) := by
  obtain ⟨c,hc,he⟩ := hp
  suffices ∀ i ≤ n, Span t 1 (V i) from this n le_rfl
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    apply Moments.poly_of_low_moments ht
    intro r hr
    have h₀ := h i hi r hr
    simp only [Finset.mul_sum] at h₀
    rw [sum_comm,sum_eq_single_of_mem (q,i) (by simp)] at h₀
    · apply mul_left_cancel₀ hc
      rw [mul_zero,mul_sum,← h₀]
      exact sum_congr rfl fun j _ => by rw [he];ring
    rintro ⟨u,v⟩ huv hn
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hn
    by_cases hq : u < q
    · exact sum_eq_zero fun j _ => by rw [hz u hq,zero_mul,mul_zero]
    by_cases hv' : v ≤ k
    · exact sum_eq_zero fun j _ => by rw [hv _ hv',mul_zero,mul_zero]
    obtain ⟨d,hd⟩ := hu u (by omega)
    have hh := (ih v (by omega) (by omega)).orthogonal ht hr
    rw [← mul_zero d,← hh,mul_sum]
    exact sum_congr rfl fun j _ => by rw [hd];ring

theorem entry_mul (F G : R) (n : ℕ) :
    entry n (F*G) = ∑ p ∈ antidiagonal n, entry p.1 F*entry p.2 G := by
  simp only [entry,layer,map_mul,coeff_mul,map_sum]

def deltaRow (k : ℕ) (x y : Fin m → RTree) (i : ℕ) (t : Fin m) :=
  remRow k i y t-remRow k i x t

def sumRow (k : ℕ) (x y : Fin m → RTree) (i : ℕ) (t : Fin m) :=
  remRow k i y t+remRow k i x t

theorem delta_entry (t : Fin m) (i : ℕ) :
    deltaRow k x y i t = entry i (rem k (y t)-rem k (x t)) := by
  simp only [deltaRow,remRow,entry,Path.layer_sub,map_sub]

theorem sum_entry (t : Fin m) (i : ℕ) :
    sumRow k x y i t = entry i (rem k (y t)+rem k (x t)) := by
  simp only [sumRow,remRow,entry,Connected.layer_add,map_add]

theorem power_entry (r : ℕ) (t : Fin m) (i : ℕ) :
    entry i (rem k (y t)^r-rem k (x t)^r) =
    emb (layer (rem k (y t)^r) i-layer (rem k (x t)^r) i) := by
  rw [entry,Path.layer_sub]

namespace Frame
variable (f : Frame g x y q w)
include f

theorem delta_low (hi : i < q) (t : Fin m) : deltaRow k x y i t = 0 := by
  rw [delta_entry,entry,layers_agree (f.first_difference _).1 hi,map_zero]

theorem sum_low (hi : i ≤ k) (t : Fin m) : sumRow k x y i t = 0 := by
  rw [sum_entry,entry,Connected.layer_add,layers_agree
    (rem_low (by rw [g.right _ (f.memR _)];have := g.short;omega)) (by omega),
    layers_agree (rem_low (by rw [g.left _ (f.memL _)];have := g.short;omega)) (by omega),
    add_zero,map_zero]

theorem solve (hn : n ≤ 2*k) (h : ∀ i ≤ n, ∀ r, r+1+1 < m →
    ∑ t, label k (x t)^r * (layer (rem k (y t)^2) (q+i)-layer (rem k (x t)^2) (q+i)) = 0) :
    Span (pts k x) 1 (sumRow k x y n) := by
  apply solve_mean f.distinct (fun _ => f.delta_low) (fun _ => f.sum_low)
    f.principal (fun _ => f.proportional) _ hn
  intro i hi r hr
  have hs := congrArg emb (h i hi r hr)
  rw [map_sum,map_zero] at hs
  apply Eq.trans _ hs
  refine sum_congr rfl fun t _ => ?_
  simp only [delta_entry,sum_entry,← entry_mul]
  rw [show (rem k (y t)-rem k (x t))*(rem k (y t)+rem k (x t)) =
      rem k (y t)^2-rem k (x t)^2 by ring,power_entry,map_mul,map_pow]
  rfl

theorem mean_before (hn : n < 2*k) : Span (pts k x) 1 (sumRow k x y n) := by
  apply f.solve hn.le
  intro i hi r hr
  apply f.moment _ 2
  have := Nat.mul_le_mul_left k (show r+2 ≤ m-1 by omega)
  rw [Nat.mul_add,mul_comm k (m-1)] at this
  have := f.order
  omega

end Frame

end StanleyM3.Gamma
