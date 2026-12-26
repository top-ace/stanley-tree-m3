module
public import StanleyM3.FiveDetails.Coordinate

/-! Normalization of the two derivative columns and interpolation over the fraction field. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


def hat (F : R) : Fr[X] := C (emb F)

theorem hat_sub (F G : R) : hat (F-G)=hat F-hat G := by simp only [hat,map_sub]
theorem lift_sub (F G : R) : liftF (F-G)=liftF F-liftF G := by simp only [liftF,map_sub,Polynomial.map_sub]
theorem lift_add (F G : R) : liftF (F+G)=liftF F+liftF G := by simp only [liftF,map_add,Polynomial.map_add]
theorem lift_mul (F G : R) : liftF (F*G)=liftF F*liftF G := by simp only [liftF,map_mul,Polynomial.map_mul]
theorem lift_homogeneous (hh : Pure n F) : liftF F=hat F*X^n := by
  rw [liftF,hh,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X];rfl

def incline (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) :=
  C (emb (den k x b z))⁻¹ * liftF (both a j x y z-both a j x y b)
def intercept (a k j : ℕ) (x y : Fin m → RTree) (b z : Fin m) :=
  C (emb (den k x b z))⁻¹ * (hat (gap k x b z) * liftF (both a j x y b)) -
  incline a k j x y b z * hat (nodes k x b)
def line (a k j : ℕ) (x y : Fin m → RTree) (b z i : Fin m) :=
  intercept a k j x y b z + incline a k j x y b z * hat (nodes k x i)
def adjusted (a k j : ℕ) (x y : Fin m → RTree) (b z i : Fin m) (B : R) :=
  liftF B - line a k j x y b z i
def scale (k : ℕ) (x : Fin m → RTree) (b z : Fin m) := hat (den k x b z)*X^k

theorem scale_coeff (k : ℕ) (x : Fin m → RTree) (b z : Fin m) (F : Fr[X]) (n : ℕ) :
    (scale k x b z * F).coeff (n+k)=emb (den k x b z)*F.coeff n := by
  rw [scale,hat,mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel]

variable (p : Point g x y q w j)
include p

theorem Point.scale_ne (hbz : b≠z) : scale k x b z≠0 :=
  mul_ne_zero (C_ne_zero.mpr (Pairing.emb_ne (p.den_ne hbz))) (pow_ne_zero _ X_ne_zero)

theorem Point.divide_scale (hbz : b≠z) {P : Fr[X]} (he : X^n ∣ scale k x b z*P) :
    X^(n-k) ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hh := X_pow_dvd_iff.mp he (i+k) (by omega)
  rw [scale_coeff] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Pairing.emb_ne (p.den_ne hbz))

theorem Point.scaled_line (hbz : b≠z) (i : Fin m) :
    hat (den k x b z) * line a k j x y b z i =
      hat (gap k x b z) * liftF (both a j x y b) +
      liftF (both a j x y z-both a j x y b)*hat (gap k x b i) := by
  have h₀ : hat (den k x b z)*C (emb (den k x b z))⁻¹=1 := by
    rw [hat,← map_mul,mul_inv_cancel₀ (Pairing.emb_ne (p.den_ne hbz)),map_one]
  rw [line,intercept,incline,mul_add,mul_sub,← mul_assoc,h₀,one_mul,
    ← mul_assoc,← mul_assoc,h₀,one_mul,← mul_assoc,← mul_assoc,h₀,one_mul]
  simp only [gap,hat_sub]
  ring

theorem Point.scaled_value (hbz : b≠z) (i : Fin m) (B : R) :
    scale k x b z * adjusted a k j x y b z i B = liftF (cleared a k j x y b z i B) := by
  rw [scale,adjusted,mul_sub,mul_right_comm _ (X^k) (line ..),p.scaled_line hbz,
    cleared]
  simp only [lift_sub,lift_mul,lift_homogeneous (p.den_pure b z),
    lift_homogeneous (show Pure k (gap k x b z) from p.node_pure z b),
    lift_homogeneous (show Pure k (gap k x b i) from p.node_pure i b)]
  ring

end StanleyM3.FiveDetails
