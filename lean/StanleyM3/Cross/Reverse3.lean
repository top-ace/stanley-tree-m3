module
public import StanleyM3.Cross.Test3

/-! Clearing the three denominators relates the reciprocal column to the square and the original column. -/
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
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

def sides (Y : TripleSeries) := Y 0*Y 1+Y 1*Y 2+Y 2*Y 0

theorem reciprocal_identity (F Y : TripleSeries) (A : Series) :
    singleRow F Y = dot3 F (fun i => (Y i-A)^2) -
      ((∑ i,Y i)-2*A) * dot3 F Y + (sides Y-A^2)*∑ i,F i := by
  simp only [singleRow,triple,dot3,sides,Fin.sum_univ_three]
  ring

theorem dot_close (hf : Low3 σ F) (hc : ∀ i,Close n (Y i) (Z i)) :
    Close (σ+n) (dot3 F Y) (dot3 F Z) := by
  rw [Close,dot3,dot3,← sum_sub_distrib,pow_add]
  apply dvd_sum
  intro i _
  rw [← mul_sub]
  exact mul_dvd_mul (hf i) (hc i)

theorem reciprocal_high (ht : X^(σ+n) ∣ ∑ i,F i) (hf : Low3 σ F)
    (hy : ∀ i,Close u (Y i) A) (hn : n≤2*u)
    (hc : X^(σ+n) ∣ dot3 F Y) : X^(σ+n) ∣ singleRow F Y := by
  rw [reciprocal_identity F Y A]
  have hv : Low3 n (fun i => (Y i-A)^2) := by
    intro i
    dsimp only
    rw [sq]
    exact mono_dvd (times_low (hy i) (hy i)) (by omega)
  exact dvd_add (dvd_sub (hf.dot hv) (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right ht _)

theorem reciprocal_sum (Y F : TripleSeries) :
    singleRow (fun i => Y i*F i) Y=(Y 0*Y 1*Y 2)*∑ i,F i := by
  simp only [singleRow,triple,Fin.sum_univ_three];ring

theorem reciprocal_close (hc : ∀ i,Close n (Y i) (Z i)) (L : TripleSeries) :
    Close n (singleRow Y L) (singleRow Z L) :=
  (((hc 0).mul_right _).mul_right _).add (((hc 1).mul_right _).mul_right _) |>.add
    (((hc 2).mul_right _).mul_right _)

theorem common_square (hc : ∀ i,Close d (Y i) (Z i)) (hu : u ≤ d)
    (hy : ∀ i,Close u (Y i) (Y a)) (i : Fin 3) :
    Close (u+d) ((Y i-Y a)^2) ((Z i-Z a)^2) := by
  rw [Close,sq_sub_sq]
  have he := (hc i).sub (hc a)
  have hv : X^u ∣ Z i-Z a := (he.symm.mono hu).dvd (hy i)
  exact times_low (dvd_add (hy i) hv) he

theorem Test3.reverse (h : Test3 k σ u r F Y a b c) (hc : ∀ i,Close d (Y i) (Z i))
    (hr : r<d) (hz : ∀ i,(Z i).coeff 0=1)
    (hv : X^(σ+(u+r)+1) ∣ singleRow F Z) : Hit (σ+(u+r)) (dot3 F Z) := by
  have ht := h.sorted
  have hs := h.small
  have hh := h.square.congr ((dot_close h.vector.low (common_square hc (ht.trans hr.le)
    (fun i => h.common i a))).mono (by omega))
  have hp : ((∑ i,Z i)-2*Z a).coeff 0=1 := by
    rw [Fin.sum_univ_three,two_mul,coeff_sub,coeff_add,coeff_add,coeff_add,hz,hz,hz,hz]
    ring
  apply unit_hit hp
  apply hh.congr
  rw [Close]
  rw [reciprocal_identity F Z (Z a)] at hv
  exact (dvd_add_left (dvd_mul_of_dvd_right (mono_dvd h.total (by omega)) _)).mp hv

end StanleyM3.Cross
