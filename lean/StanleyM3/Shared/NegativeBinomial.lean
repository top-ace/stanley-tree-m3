module
public import StanleyM3.Shared.Poles
public import Mathlib.RingTheory.PowerSeries.WellKnown
@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

def recip (b : K) (d : ℕ) : PowerSeries K :=
  PowerSeries.rescale (-b) (PowerSeries.invOneSubPow K d).val

theorem recip_mul (b : K) (d : ℕ) :
    recip b d * (↑(factor b ^ d) : PowerSeries K) = 1 := by
  have he : PowerSeries.rescale (-b) (PowerSeries.invOneSubPow K d).inv =
      (↑(factor b ^ d) : PowerSeries K) := by
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow,map_pow,map_sub,
      map_one,PowerSeries.rescale_X,map_neg,neg_mul,sub_neg_eq_add,Polynomial.coe_pow,
      factor,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,
      mul_comm (PowerSeries.C b)]
  rw [← he,recip,← map_mul,Units.val_inv,map_one]

theorem recip_coeff (b : K) (hd : 0 < d) (j : ℕ) :
    PowerSeries.coeff j (recip b d) =
      b^j*((-1:K)^j*((d-1+j).choose (d-1):K)) := by
  rw [recip,PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos K d hd,
    PowerSeries.coeff_mk,neg_eq_neg_one_mul b,mul_pow,mul_assoc,mul_left_comm]

theorem ps_front {P Q : PowerSeries K} (h : ∀ i < j, PowerSeries.coeff i P = 0) :
    PowerSeries.coeff j (P*Q) = PowerSeries.coeff j P * PowerSeries.coeff 0 Q := by
  rw [PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (j,0) (by simp)]
  rintro ⟨u,v⟩ huv hn
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hn
  rw [h u (by omega),zero_mul]

theorem ps_cancel (P : PowerSeries K) (F : K[X]) (h : F.coeff 0 = 1) :
    (∀ i < j, PowerSeries.coeff i (P*(F:PowerSeries K)) = 0) ↔ (∀ i < j, PowerSeries.coeff i P = 0) := by
  constructor
  · intro hv i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have h₀ := hv i hi
      rwa [ps_front (fun d hd => ih d hd (by omega)),Polynomial.coeff_coe,h,mul_one] at h₀
  intro hv i hi
  rw [ps_front (fun d hd => hv d (by omega)),hv i hi,zero_mul]

theorem First.ps (w : First g φ n) (hd : d ≤ m) :
    (↑((dilate ((grid φ g.beta l h).coeff n)).coeff (m-d)) : PowerSeries K) =
    (∑ b ∈ g.colors φ, PowerSeries.C (g.pole φ n d b) * recip b d) *
      (g.baseProd φ : PowerSeries K) := by
  rw [w.dilated hd,Finset.sum_mul]
  have h (b) (hb : b ∈ g.colors φ) :
      (↑(C (g.pole φ n d b)*g.cofac φ d b) : PowerSeries K) =
        PowerSeries.C (g.pole φ n d b) * recip b d * (g.baseProd φ : PowerSeries K) := by
    by_cases he : g.pole φ n d b = 0
    · simp [he]
    rw [← g.cofac_mul φ hb (g.pole_pos φ he).2,Polynomial.coe_mul,Polynomial.coe_mul,
      Polynomial.coe_C,mul_comm (↑(g.cofac φ d b) : PowerSeries K),← mul_assoc,
      mul_assoc (PowerSeries.C _),recip_mul,mul_one]
  rw [← Finset.sum_congr rfl h]
  apply PowerSeries.ext
  intro i
  rw [Polynomial.coeff_coe,finsetSum_coeff,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (Polynomial.coeff_coe ..).symm

end StanleyM3.Shared
