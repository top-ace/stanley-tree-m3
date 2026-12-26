module
public import StanleyM3.Cross.Stage

/-! Constant columns and the lowest coefficient functional. -/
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

abbrev Const3 := Fin 3 → ℚ[X]

def iso (G : Const3) : TripleSeries := fun i => C (G i)
def cells (Y : TripleSeries) (n : ℕ) : Const3 := fun i => (Y i).coeff n
def pi0 (F : TripleSeries) (σ : ℕ) := iso (cells F σ)
def sigma0 (F : TripleSeries) (σ : ℕ) (Y : TripleSeries) := dot3 (pi0 F σ) Y
def phi (F : TripleSeries) (G : Const3) := dot3 F (iso G)
def spike (F : TripleSeries) (σ : ℕ) (b c : Fin 3) :=
  pi0 F σ b * F c-F b*pi0 F σ c

theorem const_sum (F : TripleSeries) (n : ℕ) :
    ∑ i,pi0 F n i=C ((∑ i,F i).coeff n) := by
  rw [finsetSum_coeff,map_sum];rfl

theorem const_coeff (F : TripleSeries) (n : ℕ) (G : Const3) :
    sigma0 F n (iso G) = C ((phi F G).coeff n) := by
  simp only [sigma0,dot3,pi0,iso,cells,phi,finsetSum_coeff,coeff_mul_C,map_sum,map_mul]

theorem sigma_coeff (F : TripleSeries) (n : ℕ) (Y : TripleSeries) (j : ℕ) :
    (sigma0 F n Y).coeff j=(phi F (cells Y j)).coeff n := by
  simp only [sigma0,dot3,pi0,iso,cells,phi,finsetSum_coeff,coeff_mul_C,coeff_C_mul]

theorem spike_formula (ho : Order3 a b c) (hs : X^(σ+1) ∣ ∑ i,F i) (Y : TripleSeries) :
    pi0 F σ b * dot3 F Y = F b*sigma0 F σ Y + spike F σ b c*(Y c-Y a) +
      pi0 F σ b * (∑ i,F i) * Y a := by
  have he := const_sum F σ
  rw [X_pow_dvd_iff.mp hs _ (Nat.lt_succ_self _),map_zero] at he
  rw [sigma0,ho.center,ho.center (pi0 F σ),he,spike]
  ring

theorem const_hit {b : ℚ[X]} (hb : b≠0) : Hit 0 (C b) :=
  ⟨by simp,by rw [coeff_C_zero];exact hb⟩

theorem Hit.by_C {b : ℚ[X]} (h : Hit n A) (hb : b≠0) : Hit n (C b*A) := by
  simpa only [zero_add] using (const_hit hb).mul h

theorem Hit.at_C (h : Hit σ (F b)) : Hit 0 (pi0 F σ b) := const_hit h.2

theorem kill_coefficient (h : X^(n+1) ∣ phi F R') :
    sigma0 F n (iso R')=0 := by
  rw [const_coeff,X_pow_dvd_iff.mp h _ (Nat.lt_succ_self _),map_zero]

theorem spike_hit (ho : Order3 a b c) (ht : X^(σ+2*k) ∣ ∑ i,F i)
    (hb : Hit σ (F b)) (hp : 0<κ) (hk : κ<k)
    (hh : Hit (σ+κ) (phi F R')) :
    Hit (σ+κ) (spike F σ b c) ∧ R' c≠R' a := by
  have he := spike_formula ho (mono_dvd ht (by omega : σ+1 ≤ σ+2*k)) (iso R')
  rw [kill_coefficient (mono_dvd hh.1 (by omega)),mul_zero,zero_add] at he
  have hs := (hb.at_C.mul hh)
  rw [zero_add] at hs
  have hv : Hit (σ+κ) (spike F σ b c * C (R' c-R' a)) := by
    apply hs.congr
    rw [Close,phi,he,iso,iso,map_sub,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (mono_dvd ht (by omega)) _) _
  have hn : R' c ≠ R' a := by
    intro h
    exact hv.ne (by rw [h,sub_self,map_zero,mul_zero])
  rw [mul_comm] at hv
  exact ⟨(const_hit (sub_ne_zero.mpr hn)).factor (by rwa [zero_add]),hn⟩

end StanleyM3.Cross
