module
public import StanleyM3.Scaled.Root

/-! Actual bivariate substitution and the extra factor for its
positive X-powers.  All divisibilities are in power series rings. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {A A' E M D η τ y z : Fin m → PowerSeries F}
variable {H Q P : (PowerSeries F)[X]} {a : F}


def point (E : Fin m → PowerSeries F) (M₀ : PowerSeries F) (b : Fin m)
    (c L : ℕ) (p q : PowerSeries F) := -M₀-t F^c*q*E b+t F^L*p

def translated (E A : Fin m → PowerSeries F) (M₀ : PowerSeries F)
    (b : Fin m) (c L : ℕ) : (PowerSeries F)[X][X] :=
  ∏ i, (C (C (A i-M₀)+X*C (t F^c*(E i-E b)))+X*C (C (t F^L)))

def shifted (E A A' : Fin m → PowerSeries F) (M₀ : PowerSeries F)
    (b : Fin m) (c L : ℕ) := translated E A M₀ b c L-translated E A' M₀ b c L

omit [CharZero F] in
theorem eval_translated (E A : Fin m → PowerSeries F) (M₀ : PowerSeries F)
    (b : Fin m) (c L : ℕ) (p q : PowerSeries F) :
    ((translated E A M₀ b c L).eval (C p)).eval q =
      form E A (point E M₀ b c L p q) (t F^c*q) := by
  simp only [translated,eval_prod,eval_add,eval_mul,eval_C,eval_X,form,point]
  exact prod_congr rfl fun i _ => by ring

theorem root_change (hl : ∀ p q,t F^n ∣ gap E A A' p (t F^c*q))
    {p p' : PowerSeries F} (hh : t F^L ∣ p-p') (q : PowerSeries F) :
    t F^(n+L) ∣ gap E A A' p (t F^c*q)-gap E A A' p' (t F^c*q) := by
  let R (U : Fin m → PowerSeries F) := ∏ i,(X+C (U i+t F^c*q*E i))
  have he (v) : gap E A A' v (t F^c*q)=(R A-R A').eval v := by
    simp only [R,gap,form,eval_sub,eval_prod,eval_add,eval_X,eval_C,add_assoc]
  rw [he,he]
  exact variation_bound (fun v => by rw [← he];exact hl v q) hh

variable {M₀ : PowerSeries F}

theorem normal (hl : ∀ p q,t F^n ∣ gap E A A' p (t F^c*q))
    (M₀ : PowerSeries F) (b : Fin m) (L : ℕ) :
    Normal n L (shifted E A A' M₀ b c L) := by
  have he (p q) : ((shifted E A A' M₀ b c L).eval (C p)).eval q =
      gap E A A' (point E M₀ b c L p q) (t F^c*q) := by
    rw [shifted,eval_sub,eval_sub,eval_translated,eval_translated,gap]
  apply normal_of_bounds
  · intro p q
    rw [he];exact hl ..
  intro p q
  rw [he,he]
  apply root_change hl _ q
  rw [point,point,mul_zero,add_zero,add_sub_cancel_left];exact dvd_mul_right _ _

omit [CharZero F] in
theorem form_scale (hx : ∀ i,E i-E b=t F^u*η i)
    (hy : ∀ i,A i-M₀=t F^(u+c)*y i) (p q : PowerSeries F) :
    form E A (point E M₀ b c (u+c) p q) (t F^c*q) =
      t F^(m*(u+c))*form η y p q := by
  rw [form,form,Nat.mul_comm m,pow_mul,
    show (t F^(u+c))^m=∏ _ : Fin m,t F^(u+c) by simp,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [point,sub_eq_iff_eq_add.mp (hy i),sub_eq_iff_eq_add.mp (hx i),pow_add];ring

omit [CharZero F] in
theorem gap_scale (hx : ∀ i,E i-E b=t F^u*η i)
    (hy : ∀ i,A i-M₀=t F^(u+c)*y i) (hz : ∀ i,A' i-M₀=t F^(u+c)*z i)
    (p q : PowerSeries F) :
    gap E A A' (point E M₀ b c (u+c) p q) (t F^c*q) =
      t F^(m*(u+c))*gap η y z p q := by
  rw [gap,gap,form_scale hx hy,form_scale hx hz,mul_sub]

theorem projective (hx : ∀ i,E i-E b=t F^u*η i)
    (hy : ∀ i,A i-M₀=t F^(u+c)*y i) (hz : ∀ i,A' i-M₀=t F^(u+c)*z i)
    (hl : ∀ p q,t F^(m*(u+c)+f) ∣ gap E A A' p (t F^c*q)) :
    Projective η y z f (u+c) := by
  constructor
  · intro p q
    have hh := hl (point E M₀ b c (u+c) p q) q
    rw [gap_scale hx hy hz,pow_add] at hh
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ t_nonzero)).mp hh
  intro p q
  have h : t F^(u+c) ∣ point E M₀ b c (u+c) p q-point E M₀ b c (u+c) 0 q := by
    rw [point,point,mul_zero,add_zero,add_sub_cancel_left];exact dvd_mul_right _ _
  have he := root_change hl h q
  rw [gap_scale hx hy hz,gap_scale hx hy hz,← mul_sub,add_assoc,pow_add] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ t_nonzero)).mp he

end StanleyM3.Scaled
