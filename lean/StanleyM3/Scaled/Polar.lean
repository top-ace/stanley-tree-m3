module
public import StanleyM3.Scaled.Sampling

/-! Identify the second homogeneous row by differentiating twice.
Polarization replaces the two raw columns by their difference and
their mean, without requiring distinct constant terms. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {R : Type*} [CommRing R]
variable {v h y z : Fin m → R}

def family (v y : Fin m → R) (a : R) :=
  ∏ i, (C (a-v i)-X*C (y i))

def polar (v y z : Fin m → R) (a : R) :=
  ∑ i,∑ j ∈ univ.erase i,y i*z j*∏ l ∈ (univ.erase i).erase j,(a-v l)

theorem double_family (v y : Fin m → R) (a : R) :
    (derivative (derivative (family v y a))).eval 0 = polar v y y a := by
  simp only [family,derivative_prod_finset,derivative_sub,derivative_mul,derivative_X,
    derivative_C,one_mul,mul_zero,add_zero,zero_sub,map_sum,map_neg,zero_mul,neg_zero,
    eval_finsetSum,eval_prod,eval_mul,eval_C,eval_X,eval_neg,eval_sub,sub_zero,sum_mul,polar]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem polar_swap (v y z : Fin m → R) (a : R) :
    polar v y z a=polar v z y a := by
  have he (i : Fin m) : univ.erase i=univ.filter fun j => j≠i := by ext;simp
  unfold polar
  simp only [he,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · rw [h];simp
  rw [ite_eq_left h,ite_eq_left (Ne.symm h),← he,← he,mul_comm (y j),erase_right_comm]

theorem polar_sub (v y z : Fin m → R) (a : R) :
    polar v y y a-polar v z z a=polar v (y-z) (y+z) a := by
  have he : polar v (y-z) (y+z) a =
      polar v y y a+polar v y z a-polar v z y a-polar v z z a := by
    simp only [polar,Pi.sub_apply,Pi.add_apply,sub_mul,mul_add,add_mul,sum_add_distrib,
      sum_sub_distrib]
    ring
  rw [he,polar_swap v y z,add_sub_cancel_right]

theorem polar_mean (ht : ∀ i,h i+h i=y i+z i) (v : Fin m → R) (a : R) :
    polar v y y a-polar v z z a=2*(-(variation v (y-z) h).eval a) := by
  rw [polar_sub,variation,eval_neg,neg_neg,eval_finsetSum,mul_sum,polar]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_finsetSum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply,← ht,eval_mul,eval_C,skipTwo,eval_prod]
  simp only [eval_sub,eval_X,eval_C];ring

theorem coeff_two (p : R[X]) :
    (derivative (derivative p)).eval 0=2*p.coeff 2 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative]
  norm_num
  ring

theorem family_variation [IsDomain R] [CharZero R] (ht : ∀ i,h i+h i=y i+z i)
    (v : Fin m → R) (a : R) :
    (family v y a-family v z a).coeff 2=-(variation v (y-z) h).eval a := by
  apply mul_left_cancel₀ (two_ne_zero : (2:R) ≠ 0)
  rw [← coeff_two,map_sub,map_sub,eval_sub,double_family,double_family,polar_mean ht]

end StanleyM3.Scaled
