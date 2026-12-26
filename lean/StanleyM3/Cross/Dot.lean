module
public import StanleyM3.Cross.Kernel3

/-! Pointwise operations on the three columns and their weighted sums. -/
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

def Flat (n : ℕ) (Y : TripleSeries) := ∀ i j,Close n (Y i) (Y j)
def copyS (A : Series) (_ : Fin 3) := A
def cell (Y : TripleSeries) (n : ℕ) := fun i => C ((Y i).coeff n)*X^n

theorem dot_add (F Y Z : TripleSeries) : dot3 F (Y+Z)=dot3 F Y+dot3 F Z := by
  simp only [dot3,Pi.add_apply,mul_add,sum_add_distrib]

theorem dot_sub (F Y Z : TripleSeries) : dot3 F (Y-Z)=dot3 F Y-dot3 F Z := by
  simp only [dot3,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dot_mul (F Y : TripleSeries) (A : Series) :
    dot3 F (fun i => Y i*A) = dot3 F Y*A := by
  simp only [dot3,sum_mul,mul_assoc]

theorem dot_scale (F Y : TripleSeries) (A : Series) :
    dot3 F (fun i => A*Y i) = A*dot3 F Y := by
  simp only [dot3,mul_sum,mul_left_comm A]

theorem dot_copy (F : TripleSeries) (A : Series) :
    dot3 F (copyS A) = (∑ i,F i)*A := by
  rw [dot3,sum_mul];rfl

theorem dot_cell (F Y : TripleSeries) (n : ℕ) :
    dot3 F (cell Y n)=phi F (cells Y n)*X^n := dot_mul F (iso (cells Y n)) _

theorem dot_translate (h : ∀ i j,Y i-Y j=Z i-Z j) (ht : X^n ∣ ∑ i,F i) :
    Close n (dot3 F Y) (dot3 F Z) := by
  have he : Y-Z=copyS (Y 0-Z 0) := by
    funext i
    rw [Pi.sub_apply,copyS]
    linear_combination h i 0
  rw [Close,← dot_sub,he,dot_copy]
  exact dvd_mul_of_dvd_left ht _

theorem dot_cell_shift (hh : Hit n (dot3 F (cell Y k))) :
    k ≤ n ∧ Hit (n-k) (phi F (cells Y k)) := by
  rw [dot_cell,mul_comm] at hh
  have hk := hh.bounds (dvd_mul_right _ _)
  refine ⟨hk,?_⟩
  apply Hit.factor (A:=(X:Series)^k) (n:=k)
    ⟨dvd_refl _,by rw [coeff_X_pow,ite_eq_left rfl];exact one_ne_zero⟩
  rwa [Nat.add_sub_of_le hk]

theorem Flat.mono (h : Flat n Y) (hi : i≤n) : Flat i Y := fun j t => (h j t).mono hi

theorem Flat.mul (hY : Flat n Y) (hZ : Flat n Z) : Flat n (Y*Z) :=
  fun i j => (hY i j).mul (hZ i j)

theorem Flat.add (hY : Flat n Y) (hZ : Flat n Z) : Flat n (Y+Z) :=
  fun i j => (hY i j).add (hZ i j)

theorem Flat.sub (hY : Flat n Y) (hZ : Flat n Z) : Flat n (Y-Z) :=
  fun i j => (hY i j).sub (hZ i j)

theorem Flat.cancel (h : Flat n (Y*Z)) (hY : Flat n Y) (hy : ∀ i,(Y i).coeff 0=1) :
    Flat n Z :=
  fun i j => (h i j).left_cancel (hY i j) ((hy i).trans_ne one_ne_zero)

theorem Flat.coeff (h : Flat n Y) (hj : j<n) (i t : Fin 3) : (Y i).coeff j=(Y t).coeff j :=
  (h i t).coeff hj

theorem Flat.cell (h : Flat n Y) (j : ℕ) : Flat n (cell Y j) := by
  intro i t
  unfold Cross.cell
  by_cases hj : j<n
  · rw [h.coeff hj];exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)

theorem Flat.transfer (h : Flat n Y) (hc : ∀ i,Close n (Y i) (Z i)) : Flat n Z :=
  fun i j => (hc i).symm.trans ((h i j).trans (hc j))

theorem Flat.dot (hY : Flat n Y) (ht : X^(σ+n) ∣ ∑ i,F i) (hf : Low3 σ F) :
    X^(σ+n) ∣ dot3 F Y := by
  apply (dot_close hf (Z:=copyS (Y 0)) (fun i => hY i 0)).dvd
  rw [dot_copy]
  exact dvd_mul_of_dvd_left ht _

end StanleyM3.Cross
