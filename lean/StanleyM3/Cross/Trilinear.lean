module
public import StanleyM3.Cross.GeoOrder

/-! Cubic products in three rows and their polarized coefficients. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {K : Type} [CommRing K]

def triple (A B C : Fin 3 → K) := A 0*B 1*C 2+A 1*B 2*C 0+A 2*B 0*C 1
def singleRow (A B : Fin 3 → K) := triple A B B
def mixedRow (A B C : Fin 3 → K) := triple A B C + triple A C B
def pairRow (A B : Fin 3 → K) := mixedRow A 1 B
def dot3 (A B : Fin 3 → K) := ∑ i,A i * B i
def center3 (A : Fin 3 → K) (c : K) (i : Fin 3) := A i-c

theorem pairRow_eq (A B : Fin 3 → K) :
    pairRow A B = (∑ i,A i)*(∑ i,B i)-dot3 A B := by
  simp only [pairRow,mixedRow,triple,dot3,Fin.sum_univ_three,Pi.one_apply]
  ring

theorem single_center (A B : Fin 3 → K) (c : K) :
    singleRow A (center3 B c) = singleRow A B - c*pairRow A B + c^2*∑ i,A i := by
  simp only [pairRow,mixedRow,singleRow,triple,center3,Fin.sum_univ_three,Pi.one_apply]
  ring

theorem mixed_center (A B D : Fin 3 → K) (b c : K) :
    mixedRow A (center3 B b) (center3 D c) =
      mixedRow A B D - b*pairRow A D - c*pairRow A B + 2*b*c*∑ i,A i := by
  simp only [pairRow,mixedRow,triple,center3,Fin.sum_univ_three,Pi.one_apply]
  ring

theorem single_sub (A B D E : Fin 3 → K) :
    singleRow A D-singleRow B E =
      singleRow (A-B) D + (triple B (D-E) D + triple B E (D-E)) := by
  simp only [singleRow,triple,Pi.sub_apply]
  ring

theorem mixed_sub (A B T D E : Fin 3 → K) :
    mixedRow A T D - mixedRow B T E = mixedRow (A-B) T D + mixedRow B T (D-E) := by
  simp only [mixedRow,triple,Pi.sub_apply]
  ring

theorem pair_sub (A B T : Fin 3 → K) :
    pairRow A T-pairRow B T=pairRow (A-B) T := by
  simp only [pairRow,mixedRow,triple,Pi.sub_apply]
  ring

theorem pair_sub_both (A B T D : Fin 3 → K) :
    pairRow A T-pairRow B D=pairRow (A-B) T+pairRow B (T-D) :=
  mixed_sub A B 1 T D

theorem center_sub (A B : Fin 3 → K) (c : K) :
    center3 A c-center3 B c=A-B := by
  funext i;exact sub_sub_sub_cancel_right _ _ _

theorem single_observe (A B Y Z : Fin 3 → K) (c : K) :
    c^2*∑ i,(A-B) i = (singleRow A (center3 Y c)-singleRow B (center3 Z c)) -
      (singleRow A Y-singleRow B Z)+c*(pairRow A Y-pairRow B Z) := by
  rw [single_center,single_center]
  simp only [Pi.sub_apply,sum_sub_distrib]
  ring

theorem mixed_observe (A B E Y Z : Fin 3 → K) (c d : K) :
    c*pairRow (A-B) E =
      (mixedRow A E Y-mixedRow B E Z)-d*(pairRow A Y-pairRow B Z)+2*d*c*(∑ i,(A-B) i)-
      (mixedRow A (center3 E d) (center3 Y c)-mixedRow B (center3 E d) (center3 Z c)) := by
  rw [mixed_center,mixed_center,← pair_sub]
  simp only [Pi.sub_apply,sum_sub_distrib]
  ring

theorem pderiv_three (A : Fin 3 → R) (r : ℕ) :
    pderiv r (∏ i,A i) = singleRow (fun i => pderiv r (A i)) A := by
  rw [Fin.prod_univ_three,singleRow,triple,pderiv_mul,pderiv_mul]
  ring

theorem pderiv_single (A B : Fin 3 → R) (r : ℕ) :
    pderiv r (singleRow A B) = singleRow (fun i => pderiv r (A i)) B +
      mixedRow A (fun i => pderiv r (B i)) B := by
  simp only [singleRow,mixedRow,triple,map_add,pderiv_mul]
  ring

theorem geom_single (A B : Fin 3 → R) :
    geom (singleRow A B)=singleRow (geom ∘ A) (geom ∘ B) := by
  simp [singleRow,triple]

theorem geom_mixed (A B Y : Fin 3 → R) :
    geom (mixedRow A B Y)=mixedRow (geom ∘ A) (geom ∘ B) (geom ∘ Y) := by
  simp [mixedRow,triple]

end StanleyM3.Cross
