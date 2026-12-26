module
public import StanleyM3.Cross.Witness

/-! Intrinsic positive order of a nonconstant column on three rows. -/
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

structure Kernel3 (k σ κ : ℕ) (F : TripleSeries) : Prop where
  lower : 0<κ
  upper : κ<k
  total : X^(σ+2*k) ∣ ∑ i,F i
  pivot : ∃ a b c,Order3 a b c ∧ Hit σ (F b) ∧ Hit (σ+κ) (spike F σ b c)

theorem to_kernel (hf : First3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i)
    (hp : 0<κ) (hk : κ<k) (h : Hit (σ+κ) (phi F R')) : Kernel3 k σ κ F := by
  obtain ⟨b,hb⟩ := hf.sharp
  obtain ⟨a,c,ho⟩ : ∃ a c,Order3 a b c := by
    have ho : Order3 0 1 2 := ⟨by decide,by decide,by decide⟩
    rcases ho.or b with rfl|rfl|rfl
    · exact ⟨_,_,ho.swap⟩
    · exact ⟨_,_,ho⟩
    exact ⟨_,_,ho.turn⟩
  exact ⟨hp,hk,ht,a,b,c,ho,hb,(spike_hit ho ht hb hp hk h).1⟩

variable (h : Kernel3 k σ κ F)
include h

theorem Kernel3.unique (hp : 0<n) (hk : n<k) (hn : Hit (σ+n) (phi F R')) :
    n=κ := by
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  exact Nat.add_left_cancel ((spike_hit ho h.total hb hp hk hn).1.unique hs)

theorem Kernel3.null (hY : ∀ i j,Close u (Y i) (Y j)) (hn : n ≤ κ+u) (hn' : n≤2*k)
    (hy : X^(σ+n) ∣ dot3 F Y) : X^n ∣ sigma0 F σ Y := by
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  have hp := h.upper
  have he := dvd_mul_of_dvd_right hy (pi0 F σ b)
  rw [spike_formula ho (mono_dvd h.total (by omega : σ+1≤σ+2*k))] at he
  apply cancel_low hb
  exact (dvd_add_left (mono_dvd (times_low hs.1 (hY c a)) (by omega))).mp
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (mono_dvd h.total (by omega)) _) _)).mp he)

theorem Kernel3.reverse (hY : ∀ i j,Close u (Y i) (Y j)) (hn : n ≤ κ+u) (hn' : n≤2*k)
    (hy : X^n ∣ sigma0 F σ Y) : X^(σ+n) ∣ dot3 F Y := by
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  have hp := h.upper
  apply cancel_low hb.at_C
  rw [zero_add,spike_formula ho (mono_dvd h.total (by omega : σ+1≤σ+2*k))]
  exact dvd_add (dvd_add (times_low hb.1 hy)
    (mono_dvd (times_low hs.1 (hY c a)) (by omega)))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (mono_dvd h.total (by omega)) _) _)

theorem Kernel3.critical (hp : 0<n) (hn : n<k) (ht : Hit (σ+n) (phi F (cells Y u)))
    (hY : ∀ i j,Close u (Y i) (Y j)) (hu : u<k)
    (he : X^(σ+(u+n)+1) ∣ dot3 F Y) : Hit (u+n) (sigma0 F σ Y) := by
  have hx := h.unique hp hn ht
  subst n
  obtain ⟨a,b,c,ho,hb,hs⟩ := h.pivot
  have hv := (spike_hit ho h.total hb hp hn ht).2
  have hz : Hit u (Y c-Y a) := ⟨hY c a,by rw [coeff_sub];exact sub_ne_zero.mpr hv⟩
  have ht' := (hs.mul hz).neg
  rw [show σ+κ+u=σ+(u+κ) by omega] at ht'
  apply hb.factor
  apply ht'.congr
  apply Close.symm
  rw [Close,sub_neg_eq_add]
  have hf := dvd_mul_of_dvd_right he (pi0 F σ b)
  rw [spike_formula ho (mono_dvd h.total (by omega : σ+1≤σ+2*k))] at hf
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (mono_dvd h.total (by omega)) _) _)).mp hf

end StanleyM3.Cross
