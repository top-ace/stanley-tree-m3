module
public import StanleyM3.Cross.FirstThree

/-! The common kernel of the lowest functional is preserved by products up to the first possible quadratic order. -/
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

structure Safe (B : TripleSeries) (u n : ℕ) (Y : TripleSeries) : Prop where
  flat : Flat u Y
  silent : X^n ∣ dot3 B Y

theorem dot_zero (ht : (∑ i,F i)=0) (h : ∀ i,Y i=Y 0) : dot3 F Y=0 := by
  rw [show Y=copyS (Y 0) from funext h,dot_copy,ht,zero_mul]

theorem safe_common (ht : (∑ i,F i)=0) (h : ∀ i,Y i=Y 0) : Safe F u n Y := by
  refine ⟨?_,by rw [dot_zero ht h];exact dvd_zero _⟩
  intro i j
  rw [h i,h j];exact Close.refl ..

theorem safe_constant (ht : (∑ i,F i)=0) (A : Series) : Safe F u n (copyS A) :=
  safe_common ht (fun _ => rfl)

theorem Safe.add (h : Safe F u n Y) (g : Safe F u n Z) : Safe F u n (Y+Z) :=
  ⟨h.flat.add g.flat,by rw [dot_add];exact dvd_add h.silent g.silent⟩

theorem Safe.sub (h : Safe F u n Y) (g : Safe F u n Z) : Safe F u n (Y-Z) :=
  ⟨h.flat.sub g.flat,by rw [dot_sub];exact dvd_sub h.silent g.silent⟩

theorem Safe.scale (h : Safe F u n Y) (A : Series) : Safe F u n (fun i => A*Y i) :=
  ⟨fun i j => (h.flat i j).mul_left _,by rw [dot_scale];exact dvd_mul_of_dvd_right h.silent _⟩

theorem Safe.transfer (h : Safe F u n Y) (hy : ∀ i,Close u (Y i) (Z i))
    (hc : ∀ i,Close n (Y i) (Z i)) : Safe F u n Z :=
  ⟨h.flat.transfer hy,((dot_close (low3_zero F) hc).symm.mono (by omega)).dvd h.silent⟩

theorem linear_product (ht : (∑ i,F i)=0) (hy : Flat u Y) (hz : Flat u Z)
    (hn : n≤2*u) :
    Close n (dot3 F (Y*Z)) (Y 0*dot3 F Z+Z 0*dot3 F Y) := by
  have he : dot3 F (Y*Z)-(Y 0*dot3 F Z+Z 0*dot3 F Y) =
      dot3 F (center3 Y (Y 0)*center3 Z (Z 0)) := by
    rw [← add_zero (dot3 F (_*_)-_),← zero_mul (Y 0*Z 0),← ht]
    simp only [dot3,Pi.mul_apply,center3,Fin.sum_univ_three]
    ring
  rw [Close,he,dot3]
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right
    (mono_dvd (times_low (hy i 0) (hz i 0)) (by omega)) _

theorem Safe.mul (h : Safe F u n Y) (g : Safe F u n Z)
    (ht : (∑ i,F i)=0) (hn : n≤2*u) : Safe F u n (Y*Z) :=
  ⟨h.flat.mul g.flat,(linear_product ht h.flat g.flat hn).dvd
    (dvd_add (dvd_mul_of_dvd_right g.silent _) (dvd_mul_of_dvd_right h.silent _))⟩

theorem Safe.cancel (h : Safe F u n (Y*Z)) (hy : Safe F u n Y)
    (h₀ : ∀ i,(Y i).coeff 0=1) (ht : (∑ i,F i)=0) (hn : n≤2*u) : Safe F u n Z := by
  have hz := h.flat.cancel hy.flat h₀
  exact ⟨hz,unit_cancel (h₀ 0)
    ((dvd_add_left (dvd_mul_of_dvd_right hy.silent _)).mp
      ((linear_product ht hy.flat hz hn).symm.dvd h.silent))⟩

theorem Safe.cell (h : Safe (pi0 F σ) u n Y) (j : ℕ) :
    Safe (pi0 F σ) u n (Cross.cell Y j) := by
  refine ⟨h.flat.cell j,?_⟩
  rw [dot_cell]
  by_cases hj : j<n
  · have he := X_pow_dvd_iff.mp h.silent _ hj
    change (sigma0 F σ Y).coeff j=0 at he
    rw [sigma_coeff] at he
    have hv : phi (pi0 F σ) (cells Y j)=0 := (const_coeff F σ _).trans (by rw [he,map_zero])
    rw [hv,zero_mul];exact dvd_zero _
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem safe_sum {ι : Type} {Z : Fin 3 → ι → Series} (S : Finset ι)
    (h : ∀ t ∈ S,Safe F u n (fun i => Z i t)) :
    Safe F u n (fun i => ∑ t ∈ S,Z i t) := by
  refine ⟨fun i j => Close.sum S fun t ht => (h t ht).flat i j,?_⟩
  simp only [dot3,mul_sum]
  rw [sum_comm]
  exact dvd_sum fun i hi => (h i hi).silent

end StanleyM3.Cross
