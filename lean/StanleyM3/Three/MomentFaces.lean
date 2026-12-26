module
public import StanleyM3.Three.MomentIdentities

/-! Extract the first and second moments up to the cost cutoff.
The third derivative measures the moment of one quadratic and one
linear term. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open MvPolynomial (pderiv)
open HighCol (At)

theorem face_zero (hs : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (hF : At (free S F) w (p r^t*G)) (ht : 0 < t) : X^(w+1) ∣ geom F := by
  have he := low_geom hF.dvd hs
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
  · rw [← clear_coeff hs,hF.coeff,map_mul,map_pow,clear_high (hs _ hr),zero_pow ht.ne',zero_mul]
  exact X_pow_dvd_iff.mp he _ hi

theorem face_single (hs : ∀ i ∈ S, 1 < i) (hr : r ∈ S) (hi : i ∈ S)
    (hF : At (free S F) w (p r^t*G)) (ht : 2 ≤ t) : X^(w+1) ∣ geom (pderiv i F) := by
  have he := low_geom (low_one hF.dvd hi (hs _ hi)) hs
  apply X_pow_dvd_iff.mpr
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
  · rw [← clear_coeff hs,← free_pd hi (hs _ hi),hF.coeff]
    change read i (p r^t * G) = 0
    have hz : read i (p r^t) = 0 := by
      rw [read,MvPolynomial.pderiv_pow,map_mul,map_mul,map_pow,clear_high (hs _ hr),
        zero_pow (by omega : t-1 ≠ 0)]
      ring
    rw [read_mul,hz,map_pow,clear_high (hs _ hr),zero_pow (by omega : t ≠ 0)]
    ring
  exact X_pow_dvd_iff.mp he _ hj

theorem face_double (hs : ∀ i ∈ S, 1 < i) (hr : r ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hF : At (free S F) w (p r^2*G)) :
    X^w ∣ geom (pderiv j (pderiv i F)) ∧
      (geom (pderiv j (pderiv i F))).coeff w = (if i=r ∧ j=r then 2*clearMarks G else 0) := by
  refine ⟨low_geom (low_one (low_one hF.dvd hi (hs _ hi)) hj (hs _ hj)) hs,?_⟩
  rw [← clear_coeff hs,← free_pd hj (hs _ hj),← free_pd hi (hs _ hi),hF.coeff]
  change read2 j i (p r^2 * G) = _
  have hv : read2 j i (p r) = 0 := by
    by_cases h : i = r
    · simp [read2,read,p,h]
    rw [read2,read,show pderiv i (p r) = 0 from MvPolynomial.pderiv_X_of_ne (Ne.symm h),
      map_zero,map_zero]
  rw [read2_mul,read_sq,read_sq,sq,read2_mul,read_p,read_p,hv,clear_high (hs _ hr),
    map_mul,clear_high (hs _ hr)]
  split_ifs <;> first | ring1 | grind

theorem cancel_two {K : Type} [CommRing K] [IsDomain K] [CharZero K] {H : K[X]}
    (h : X^w ∣ 2*H) : X^w ∣ H := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have he := X_pow_dvd_iff.mp h i hi
  rw [← map_ofNat Polynomial.C 2,coeff_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

def secondHead (a : ℕ) (l h : Multiset RTree) (S : Finset ℕ) (N : ℕ → R) :=
  N 2 * (free S (sumShift a l h)).coeff 0 - 2*N 1

theorem clear_second (hc : clearMarks (N 2) = 0) :
    clearMarks (secondHead a l h S N) = -(2*clearMarks (N 1)) := by
  rw [secondHead,map_sub,map_mul,hc,zero_mul,zero_sub,map_mul,map_ofNat]

theorem read_second (hc : clearMarks (N 2) = 0) (hz : pderiv z (N 2) = 0) :
    read z (secondHead a l h S N) = -(2*read z (N 1)) := by
  rw [secondHead,read,map_sub,map_sub,MvPolynomial.pderiv_mul,hz,zero_mul,zero_add,map_mul clearMarks,hc,zero_mul,
    zero_sub,two_mul,map_add,map_add,read,two_mul]

end StanleyM3.Three

