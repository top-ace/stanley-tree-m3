module
public import StanleyM3.Cross.Trilinear

/-! Order estimates for products centered on one row. -/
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
variable {n d r i j t k σ q : ℕ} {A B C' D : Series}
variable {Y Z L M U V W F G : TripleSeries}

def Low3 (n : ℕ) (U : TripleSeries) : Prop := ∀ i,X^n ∣ U i

theorem low3_zero (U : TripleSeries) : Low3 0 U := fun i => by simp

theorem Low3.mono (hu : Low3 n U) (hi : i≤n) : Low3 i U :=
  fun j => mono_dvd (hu j) hi

theorem Low3.dot (hu : Low3 n U) (hv : Low3 d V) : X^(n+d) ∣ dot3 U V := by
  unfold dot3
  exact dvd_sum fun i _ => times_low (hu i) (hv i)

theorem Low3.sum (hu : Low3 n U) : X^n ∣ ∑ i,U i := dvd_sum fun i _ => hu i

theorem triple_low (hu : Low3 n U) (hv : Low3 d V) (hw : Low3 r W) :
    X^(n+d+r) ∣ triple U V W :=
  dvd_add (dvd_add (times_low (times_low (hu 0) (hv 1)) (hw 2))
    (times_low (times_low (hu 1) (hv 2)) (hw 0)))
    (times_low (times_low (hu 2) (hv 0)) (hw 1))

theorem mixed_low (hu : Low3 n U) (hv : Low3 d V) (hw : Low3 r W) :
    X^(n+d+r) ∣ mixedRow U V W :=
  dvd_add (triple_low hu hv hw) (by rw [add_right_comm];exact triple_low hu hw hv)

theorem pair_low (hu : Low3 n U) (hv : Low3 d V) : X^(n+d) ∣ pairRow U V :=
  mixed_low hu (low3_zero 1) hv

theorem triple_error (hu : Low3 n (U-V)) (hy : Low3 k Y) (hz : Low3 k Z)
    (hd : Low3 (n+k) (Y-Z)) : X^(n+2*k) ∣ singleRow U Y-singleRow V Z := by
  rw [single_sub,show n+2*k=n+k+k by omega]
  refine dvd_add (triple_low hu hy hy) (dvd_add ?_ ?_)
  · simpa only [zero_add] using triple_low (low3_zero V) hd hy
  simpa only [zero_add,show k+(n+k)=n+k+k by omega] using triple_low (low3_zero V) hz hd

theorem mixed_error (hu : Low3 n (U-V)) (hy : Low3 k Y) (hf : Low3 r F)
    (hd : Low3 (n+k) (Y-Z)) : X^(n+k+r) ∣ mixedRow U F Y-mixedRow V F Z := by
  rw [mixed_sub]
  exact dvd_add (by rw [add_right_comm];exact mixed_low hu hf hy)
    (by rw [add_comm];simpa only [zero_add] using mixed_low (low3_zero V) hf hd)

theorem same_error (hd : Low3 n (Y-Z)) (W : TripleSeries) :
    X^n ∣ singleRow W Y-singleRow W Z := by
  rw [single_sub,sub_self,show singleRow 0 Y=0 by simp [singleRow,triple],zero_add]
  exact dvd_add (by simpa using triple_low (low3_zero W) hd (low3_zero Y))
    (by simpa using triple_low (low3_zero W) (low3_zero Z) hd)

theorem dot_pair (hu : X^n ∣ ∑ i,U i) (hp : X^n ∣ pairRow U Y) : X^n ∣ dot3 U Y := by
  rw [pairRow_eq] at hp
  exact (dvd_sub_right (dvd_mul_of_dvd_left hu _)).mp hp

theorem vec_degree (h : ∀ i,(U i).natDegree ≤ n) : (∑ i,U i).natDegree ≤ n := by
  simp only [Fin.sum_univ_three]
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (h _) (h _)) (h _)

end StanleyM3.Cross
