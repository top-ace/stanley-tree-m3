module
public import StanleyM3.Scaled.Interpolate

/-! Scaled root comparison over power series in characteristic zero.
Only one row of the off-diagonal divisibilities and only one genuine
root are needed.  The means are specified without dividing by two. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {A A' E M D η τ y z : Fin m → PowerSeries F}
variable {H Q P : (PowerSeries F)[X]} {a : F}


theorem mean_halves (hD : ∀ i,t F^L ∣ A i-A' i)
    (hm : ∀ i,M i+M i=A i+A' i) (hM : ∀ i,t F^L ∣ M i-M b) :
    ∃ y z τ : Fin m → PowerSeries F,
      (∀ i,A i-M b=t F^L*y i) ∧ (∀ i,A' i-M b=t F^L*z i) ∧
      (∀ i,M i-M b=t F^L*τ i) ∧ τ b=0 ∧ ∀ i,τ i+τ i=y i+z i := by
  have ht : IsUnit (2 : PowerSeries F) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_ofNat]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hv (i) : t F^L ∣ A i-M b := by
    apply ht.dvd_mul_left.mp
    convert dvd_add (hD i) (dvd_add (hM i) (hM i)) using 1
    linear_combination -(hm i)
  have hw (i) : t F^L ∣ A' i-M b := by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub (hv i) (hD i)
  choose y hy using hv
  choose z hz using hw
  choose τ hτ using hM
  refine ⟨y,z,τ,hy,hz,hτ,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero L (t_nonzero (F:=F)))
    rw [← hτ,sub_self,mul_zero]
  intro i
  apply mul_left_cancel₀ (pow_ne_zero L (t_nonzero (F:=F)))
  rw [mul_add,mul_add,← hτ,← hy,← hz]
  linear_combination hm i

def Conclusion (E A A' M : Fin m → PowerSeries F) (b : Fin m) (u c w : ℕ) :=
  Normal (w+(m-1)*c) (u+c) (shifted E A A' (M b) b c (u+c)) ∧
  ∃ η τ : Fin m → PowerSeries F,
    (∀ i,E i-E b=t F^u*η i) ∧ (∀ i,M i-M b=t F^(u+c)*τ i) ∧ Affine η τ (u+1)

theorem scaled (hc : 0<c) (hi : Function.Injective E)
    (hE : ∀ i,t F^u ∣ E i-E b) (hD : ∀ i,t F^(u+c) ∣ A i-A' i)
    (hm : ∀ i,M i+M i=A i+A' i) (hM : ∀ i,t F^(u+c) ∣ M i-M b)
    (hcross : ∀ j,b≠j → t F^c*(E b-E j) ∣ A b-A' j)
    (hw : Window E A A' b c (w+(m-1)*c)) (hl : Leading E A A' b w) :
    Conclusion E A A' M b u c w := by
  have h₀ := root_cost hl hcross hw
  refine ⟨normal h₀ (M b) b (u+c),?_⟩
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le (scale_floor hl (hD b) hE)
  have h₁ : w+(m-1)*c=m*(u+c)+f := by
    have hu : (m-1)*u+u=m*u := by
      rw [← Nat.succ_mul,show (m-1).succ=m by have := b.isLt;omega]
    have hv : (m-1)*c+c=m*c := by
      rw [← Nat.succ_mul,show (m-1).succ=m by have := b.isLt;omega]
    rw [Nat.mul_add];omega
  rw [h₁] at h₀
  choose η hη using hE
  obtain ⟨y,z,τ,hy,hz,hτ,ht,ht'⟩ := mean_halves hD hm hM
  obtain ⟨H,a,ha,hH,he⟩ := hl
  have hd (i) : A i-A' i=t F^(u+c)*(y-z) i := by
    rw [Pi.sub_apply,mul_sub,← hy,← hz,sub_sub_sub_cancel_right]
  have hx : Function.Injective η := by
    intro i j hij
    apply hi
    exact sub_left_injective (show E i-E b=E j-E b by rw [hη,hη,hij])
  have hb : η b=0 := by
    apply mul_left_cancel₀ (pow_ne_zero u (t_nonzero (F:=F)))
    rw [← hη,sub_self,mul_zero]
  exact ⟨η,τ,hη,hτ,interpolate hc hx hb ht ht' ha hH (row_scale hη hd hf he)
    (projective hη hy hz h₀)⟩

end StanleyM3.Scaled
