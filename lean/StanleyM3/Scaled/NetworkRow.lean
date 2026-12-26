module
public import StanleyM3.Scaled.NetworkWindow

/-! Convert the moment head into the unscaled residue condition with
the sign convention of the node polynomial in interpolation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open Many (T Network Van Tests moments edge delta)
open scoped Classical
variable {m k d e u c n w W : ℕ} {A A' E B B' Z J M : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {b i j : Fin m}

open GeoRows.Rigidity (shifted_test shifted_edge)

theorem negative_test {x D : Fin m → T}
    (ht : Tests x D w 1 1) (hh : edge x D w 1≠0) :
    Tests (-x) D w 1 1 ∧ edge (-x) D w 1≠0 := by
  have he (k) : moments (-x) D k=(-1:T)^k*moments x D k := by
    rw [moments,moments,mul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.neg_apply,neg_pow];ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k;rw [he];exact (ht.all k).left _
  · intro k hk;rw [he];exact (ht.low k hk).left _
  rw [edge,he,Many.coeff_low_mul (ht.all _)]
  exact mul_ne_zero (by simp [← constantCoeff_apply]) hh

theorem lift_row (E A A' : Fin m → T) (b : Fin m) :
    row (offset (rows E) b) (rows A-rows A') =
      (SixDetails.nodalSum (-(fun i => E i-E b)) (delta A A')).map embed := by
  simp only [row,except,SixDetails.nodalSum,SixDetails.omitted,offset,rows,delta,
    Pi.sub_apply,Pi.neg_apply,Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_mul,
    Polynomial.map_add,Polynomial.map_neg,map_C,map_X,map_add embed,map_neg,sub_eq_add_neg]

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem network_leading (b : Fin m) : Leading (rows E) (rows A) (rows A') b w := by
  obtain ⟨ht,hh⟩ := negative_test (shifted_test q.regularD b) (shifted_edge q.regularD q.headD b)
  obtain ⟨a,H,ha,he⟩ := SixDetails.normalize (by have := q.size;omega) ht hh
  refine ⟨C (PowerSeries.C a)+C (t ℚ)*H.map embed,a,ha,?_,?_⟩
  · rw [Polynomial.map_add,Polynomial.map_mul,map_C,map_C,red_t,map_zero,zero_mul,add_zero]
    simp [red]
  rw [lift_row,he,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,
    map_C,map_C,map_C,map_pow,embed_X,embed_C]

theorem distinct : Function.Injective (rows E) := by
  intro i j h
  by_contra he
  apply (q.e_order _ _ he).2
  rw [← embed_coeff,map_sub,show embed (E i)=embed (E j) from h,sub_self,map_zero]

theorem height (b i : Fin m) : t ℚ^u ∣ rows E i-rows E b := by
  rw [rows,rows,← map_sub,embed_low]
  by_cases h : i=b
  · rw [h,sub_self];exact Van.zero _
  exact (show Van (ρ i b) _ from (q.e_order i b h).1).down (q.between i b h).1

theorem cross (h : b≠j) (hc : Van (ρ b j+c) (A b-A' j)) :
    t ℚ^c*(rows E b-rows E j) ∣ rows A b-rows A' j := by
  obtain ⟨R,hR⟩ := (q.e_order b j h).1
  have hu : IsUnit (embed R) := by
    have hh := (q.e_order b j h).2
    rw [hR,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hh
    rw [PowerSeries.isUnit_iff_constantCoeff,← PowerSeries.coeff_zero_eq_constantCoeff,
      embed_coeff]
    exact isUnit_iff_ne_zero.mpr hh
  rw [rows,rows,rows,rows,← map_sub,← map_sub,hR,map_mul,map_pow,embed_X,← mul_assoc,
    ← pow_add,Nat.add_comm c]
  exact ((mul_dvd_left_iff_isUnit (pow_ne_zero _ t_nonzero)).mpr hu).trans
    ((embed_low _ _).mpr hc)

end StanleyM3.Scaled
