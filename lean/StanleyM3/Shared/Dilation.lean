module
public import StanleyM3.Shared.LayerFormula

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S]

/-- Change (x,W) to (U-1,UW), with U the outer variable. -/
def liftBase : S[X] →+* S[X][X] :=
  (mapRingHom C).comp (taylorAlgHom (-1)).toRingHom

def dilate : S[X][X] →+* S[X][X] := eval₂RingHom liftBase (C X*X)

theorem dilate_C (A : S[X]) : dilate (C A) = (taylor (-1) A).map C := eval₂_C _ _

theorem dilate_X : dilate (X : S[X][X]) = C X*X := eval₂_X _ _

theorem dilate_entry (F : S[X][X]) (i j : ℕ) :
    ((dilate F).coeff i).coeff j =
      (taylor (-1) (F.coeff j)*X^j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,coeff_add,coeff_add,hp,hq,coeff_add,map_add,add_mul,coeff_add]
  | monomial n A =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,dilate_C,map_pow,dilate_X,mul_pow,
      ← map_pow,← mul_assoc,coeff_mul_X_pow',coeff_C_mul_X_pow]
    split
    · next h =>
      rw [coeff_mul_C,coeff_map,coeff_C_mul_X_pow]
      split <;> simp_all [coeff_mul_X_pow']
    next h =>
      rw [coeff_zero]
      split <;> simp_all [coeff_mul_X_pow']

def factor (b : S) : S[X] := 1+X*C b

theorem dilate_line (b : S) : dilate (line b) = C (factor b)*X := by
  rw [line,map_add,map_add,map_one,dilate_C,taylor_X,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_C,map_mul,dilate_X,dilate_C,taylor_C,Polynomial.map_C,factor,map_add,
    map_one,map_mul,map_neg,map_one,map_neg,map_one]
  ring

theorem dilate_along (b : S) (P : S[X]) (i : ℕ) :
    (dilate (along b P)).coeff i = C (P.coeff i)*factor b^i := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,map_add,coeff_add,hp,hq,coeff_add,map_add,add_mul]
  | monomial n u =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,along_C,map_pow,along_X,map_mul,
        dilate_C,taylor_C,Polynomial.map_C,map_pow,dilate_line,mul_pow,← map_pow,← mul_assoc,
        ← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

end StanleyM3.Shared
