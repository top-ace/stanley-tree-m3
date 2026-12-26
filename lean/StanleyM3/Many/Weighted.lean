module
public import StanleyM3.Many.ProjectionTest

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

/-- A high-precision comparison of projected powers before cancelling
a power common to all entries. -/
def RangeTest (x y z : Fin m → T) (u n : ℕ) :=
  ∀ (c d a : T) (Y Z : Fin m → T), Van u d →
    (∀ i, line x y c d i-a=X^(2*u)*Y i) →
    (∀ i, line x z c d i-a=X^(2*u)*Z i) →
    ∀ k<m, Van n (power Y k-power Z k)

theorem power_scale (h : ∀ i, A i=X^u*U i) (k : ℕ) :
    power A k = X^(u*k)*power U k := by
  rw [power,power,mul_sum]
  exact sum_congr rfl fun i _ => by rw [h,mul_pow,← pow_mul]

theorem power_same (h : ∀ i,Van n (A i-A' i)) (k : ℕ) :
    Van n (power A k - power A' k) := by
  rw [← trunc_eq,pow_trunc,pow_trunc]
  exact congrArg (fun f => power f k) (funext fun i => trunc_eq.mpr (h i))

theorem shrink (hx : ∀ i, A i=X^u*U i) (hy : ∀ i, A' i=X^u*U' i)
    (h : Van (u*k+n) (power A k-power V k)) (hc : ∀ i,Van (u+n) (A' i-V i)) :
    Van n (power U k-power U' k) := by
  have hv (i) : Van u (V i) := by
    have hh := (hc i).symm.down (Nat.le_add_right u n)
    have he := hh.add (show Van u (A' i) by rw [hy];exact dvd_mul_right _ _)
    rwa [sub_add_cancel] at he
  choose L hl using fun i => (hv i).dvd
  rw [power_scale hx,power_scale hl,← mul_sub] at h
  exact h.unscale.trans (power_same (A:=L) (A':=U') (fun i => by
    have he := (hc i).symm
    rw [hy,hl,← mul_sub] at he
    exact he.unscale) k)

def renorm (U A : Fin m → T) (i) := U i*A i

theorem normalized_test (h : ∀ i, A i*U i=D) (h' : ∀ i, A' i*U' i=D)
    (hu : ∀ i,(A i).coeff 0≠0) (he : ∀ i,Van (2*u+n) (U i-U' i))
    (hc : ∀ c d : T,Van u d → ∀ k<m,
      Van (2*u*(m-1)+n) ((opening A A' E B B' c d).coeff k)) :
    RangeTest (renorm U E) (renorm U B) (renorm U B') u n := by
  intro c d a Y Z hd hy hz k hk
  have hp (j) (hj : j<m) := moments_lift h h' hu (hc c d hd) hj
  have hv := translate_power hp a hk
  have hl := Nat.mul_le_mul_left (2*u) (show k≤m-1 by omega)
  apply shrink (u:=2*u) (A:=fun i => U i*line E B c d i-a)
    (A':=fun i => U i*line E B' c d i-a) _ _ (hv.down (Nat.add_le_add_right hl _))
  · intro i
    rw [sub_sub_sub_cancel_right,← sub_mul]
    exact (he i).right _
  · intro i
    rw [← hy];unfold line renorm;ring
  intro i
  rw [← hz];unfold line renorm;ring

end StanleyM3.Many
