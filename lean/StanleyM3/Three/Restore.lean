module
public import StanleyM3.Three.Placements

/-! Restoring the smaller factor and the original root variable for
completion. Only the constant coefficient of the smaller factor in
the unmarked weights survives. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open Finset
open MvPolynomial (pderiv)

def plugRoot (a : ℕ) (N : ℕ → R) := N 0 + N 1*p a + N 2*(p a)^2
def restored (a : ℕ) (S : Finset ℕ) (u : Multiset RTree) (N : ℕ → R) :=
  plugRoot a N * minor S u

theorem read_minor (hS : ∀ i ∈ S, 1 < i) (hi : i ∈ S)
    (ht : total u < i) : read i (minor S u) = 0 := by
  rw [minor,read_free hS hi,slice,
    Connected.pderiv_of_degree ((forest_bound u).1.trans_lt ht),map_zero geom,coeff_zero]

theorem plug_const (ha : 1<a) (N : ℕ → R) :
    clearMarks (plugRoot a N) = clearMarks (N 0) := by
  rw [plugRoot,map_add,map_add,map_mul,map_mul,map_pow,clear_high ha]
  ring

theorem plug_first (ha : 1<a) (i : ℕ) (N : ℕ → R) :
    read i (plugRoot a N) = read i (N 0) + clearMarks (N 1) * (if i=a then 1 else 0) := by
  rw [plugRoot,read_add,read_add,read_mul,read_mul,read_sq,read_p,map_pow,clear_high ha]
  ring

theorem plug_second (ha : 1<a) (hz : z < a) (i : ℕ) (N : ℕ → R) :
    read2 i z (plugRoot a N) = read2 i z (N 0) + read z (N 1) * (if i=a then 1 else 0) := by
  have he : pderiv z (p a) = 0 := MvPolynomial.pderiv_X_of_ne hz.ne'
  have hh : pderiv z ((p a)^2) = 0 := by rw [MvPolynomial.pderiv_pow,he,mul_zero]
  rw [read2,plugRoot,map_add,map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,
    he,hh,mul_zero,mul_zero,add_zero,add_zero]
  exact plug_first ha i (fun j => pderiv z (N j))

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem a_big : 1<a := P.big.trans (P.ordered.trans_le P.top)

theorem full_factor (ha : a ∈ S) :
    (free S (delta l h u v)).coeff w = p r^t * restored a S u N := by
  let D := transformed a l h u v (free S)
  have he := stage_eval_at D w (free S (p a)) P.precision
  have hb : (stage D w).natDegree < 4 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [stage_coeff,show D = (mark a (delta l h u v)).map (free S).toRingHom from rfl,coeff_map,
      coeff_eq_zero_of_natDegree_lt (q.degree.trans_lt hi),map_zero,coeff_zero]
  have hp : (free S (p a)).coeff 0 = p a := by
    rw [free_p,ite_eq_left ha,coeff_add,coeff_C_zero,coeff_C_mul_X_pow,
      ite_eq_right (by have := P.a_big;omega),zero_add]
  have hc i : (stage D w).coeff i = p r^t * (N i*minor S u) := by
    rw [stage_coeff,show D = transformed .. from rfl,transformed_coeff,P.whole]
  rw [hp,eval_eq_sum_range' hb] at he
  simp only [sum_range_succ,sum_range_zero,hc,
    P.weight (show 2*(3-3)<t by have := P.power;omega),mul_zero,zero_mul,add_zero,zero_add,
    pow_zero,pow_one,mul_one] at he
  have ht : D.eval (free S (p a)) = free S (delta l h u v) := cost_full ..
  rw [ht] at he
  rw [← he,restored,plugRoot]
  ring

theorem full_const : clearMarks (restored a S u N) = clearMarks (N 0) := by
  rw [restored,map_mul,plug_const P.a_big,clear_minor (fun _ h => P.above h),mul_one]

theorem full_first (h₀ : clearMarks (N 0) = 0) (i : ℕ) :
    read i (restored a S u N) = read i (N 0) + clearMarks (N 1) * (if i=a then 1 else 0) := by
  rw [restored,read_mul,plug_first P.a_big,plug_const P.a_big,h₀,
    clear_minor (fun _ h => P.above h),mul_one,zero_mul,add_zero]

theorem full_second (hz : z < a) (hi : i ∈ S) (hs : s < i) (hs' : s < z)
    (h₀ : clearMarks (N 0) = 0) :
    read2 i z (restored a S u N) = read2 z i (N 0) + read z (N 1) * (if i=a then 1 else 0) := by
  have hu : total u < i := q.totL.trans_lt hs
  have hv : total u < z := q.totL.trans_lt hs'
  rw [restored,read2_mul,plug_second P.a_big hz,plug_const P.a_big,h₀,
    read_minor (fun _ h => P.above h) hi hu,read_minor (fun _ h => P.above h) P.prev hv,
    clear_minor (fun _ h => P.above h)]
  simp only [read2,read]
  rw [MvPolynomial.pderiv_comm i z]
  ring

end Stripped
end StanleyM3.Three

