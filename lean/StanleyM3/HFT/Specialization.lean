module
public import StanleyM3.HFT.Bar
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

omit [CharZero E] in
theorem low_equal (hi : Independent π r) (hj : j < r)
    (ha : LowPoly (j+1) N) (hb : LowPoly (j+1) Q)
    (he : N.map π = Q.map π) : N = Q := by
  ext i : 2
  have h := congrArg (fun f : E[X] => f.coeff i) he
  rw [coeff_map,coeff_map] at h
  exact hi j hj _ _ (ha.coeff i) (hb.coeff i) h

omit [CharZero E] in
/-- Eliminate the scalar by a two-coefficient determinant. Only a
coefficient surviving the bar is needed, with no division at all. -/
theorem specialize_scalar (hi : Independent π r) (hj : j < r)
    (ha : LowPoly (j+1) N) (hb : LowPoly (j+1) Q)
    {c : E} (he : N.map π = C c * Q.map π) (hn : Q.map barR ≠ 0) :
    ∃ a b : ℚ[X], a ≠ 0 ∧ C a * N.map barR = C b * Q.map barR := by
  let i := (Q.map barR).natDegree
  refine ⟨(Q.map barR).coeff i,(N.map barR).coeff i,leadingCoeff_ne_zero.mpr hn,?_⟩
  have hh (k : ℕ) : π (N.coeff k) = c * π (Q.coeff k) := by
    have e := congrArg (fun f : E[X] => f.coeff k) he
    rwa [coeff_map,coeff_C_mul,coeff_map] at e
  ext k : 2
  rw [coeff_C_mul,coeff_C_mul,coeff_map,coeff_map,coeff_map,coeff_map,← map_mul,← map_mul]
  apply congrArg barR
  apply hi (j+1-1) (by omega)
  · rw [map_mul,hb.coeff,ha.coeff]
  · rw [map_mul,ha.coeff,hb.coeff]
  · rw [map_mul,map_mul,hh,hh]; ring

theorem oneX_ne : (1+(X : ℚ[X])) ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp at e

theorem stripped_ne (v : RTree) : stripped v ≠ 0 := (v.L_monic.map _).ne_zero

theorem stripped_nonconstant (v : RTree) (b : ℚ[X]) : stripped v ≠ C b := by
  intro e
  have h := congrArg natDegree e
  rw [stripped,v.L_monic.natDegree_map,L_degree,natDegree_C] at h
  exact v.order_pos.ne' h

theorem barred_whole {z y v : RTree} (he : z.order = y.order)
    (a b : ℚ[X]) (ha : a ≠ 0)
    (h : C a * (stripped v * (barred z - barred y)) = C b * stripped y) : z = y := by
  have h1 := congrArg (eval 1) h
  rw [eval_mul,eval_mul,eval_sub,eval_mul,eval_C,eval_C,
      (barred_values z).1,(barred_values y).1,(barred_values y).2,he,sub_self,
      mul_zero,mul_zero] at h1
  have hb := (mul_eq_zero.mp h1.symm).resolve_right (pow_ne_zero _ oneX_ne)
  rw [hb,map_zero,zero_mul] at h
  exact barred_injective (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha))).resolve_left (stripped_ne _)))

theorem barred_max {z w v : RTree} (he : z.order = w.order) (hne : z ≠ w)
    (a b d : ℚ[X]) (ha : a ≠ 0)
    (h : C a * (C d * barred z - stripped v * (barred z - barred w)) =
      C b * (barred z - barred w)) : False := by
  have h1 := congrArg (eval 1) h
  simp only [eval_mul,eval_sub,eval_C,(barred_values z).1,(barred_values w).1,he,
    sub_self,mul_zero,sub_zero] at h1
  have hd := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha)).resolve_right
    (pow_ne_zero _ oneX_ne)
  rw [hd,map_zero,zero_mul,zero_sub,show C a * -(stripped v * (barred z - barred w)) =
      (-C a * stripped v) * (barred z-barred w) by ring] at h
  have hu := mul_right_cancel₀ (sub_ne_zero.mpr (fun e => hne (barred_injective e))) h
  have hn := congrArg natDegree hu
  rw [natDegree_mul (neg_ne_zero.mpr (C_ne_zero.mpr ha)) (stripped_ne _),natDegree_neg,
    natDegree_C,natDegree_C,stripped,v.L_monic.natDegree_map,L_degree,zero_add] at hn
  exact v.order_pos.ne' hn

end StanleyM3.HFT.High
