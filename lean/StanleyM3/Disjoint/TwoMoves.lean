module
public import StanleyM3.Disjoint.Room
public import StanleyM3.Disjoint.Pole

/-! With two free marks, only the later one can occur twice.
The second derivative is kept as a scalar multiple of the coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open StanleyM3.Path (E E_eq)
open MvPolynomial (pderiv pderiv_mul)
variable {K : Type} [CommRing K] [Algebra ℚ K] [IsDomain K] [CharZero K]
variable {T : R →ₐ[ℚ] K} {D : ℕ → K} {i j : ℕ} {F : R}

omit [Algebra ℚ K] in
theorem affine_eval (P : K[X]) (d e : K) (hd : derivative P = C d + X*C e) :
    2 * P.eval 1 = 2 * (P.eval 0 + d) + e := by
  have hz : derivative (C 2 * P - (C (2*d)*X + C e * X^2)) = 0 := by
    rw [derivative_sub,derivative_C_mul,hd,derivative_add,derivative_C_mul,derivative_C_mul,
      derivative_X,derivative_X_pow,map_mul]
    norm_num
    ring
  have he := congrArg (eval 1) (eq_C_of_derivative_eq_zero hz)
  rw [eval_sub,eval_mul,eval_C,eval_add,eval_mul,eval_C,eval_X,eval_mul,eval_C,eval_pow,
    eval_X,eval_C,coeff_zero_eq_eval_zero] at he
  simp only [eval_sub,eval_mul,eval_C,eval_add,eval_X,eval_pow,one_pow,mul_one,mul_zero,
    zero_pow (show 2 ≠ 0 by decide),zero_add,sub_zero] at he
  linear_combination he

theorem two_moves (hij : i ≠ j) (hD : ∀ r ∉ ({i,j} : Finset ℕ), D r = 0)
    (hh : pderiv i (pderiv i F) = 0)
    (hm : pderiv j (pderiv i F) = 0)
    (ht : pderiv j (pderiv j (pderiv j F)) = 0) :
    2 * moved T D F = 2 * (T F + D i*T (pderiv i F) + D j*T (pderiv j F)) +
      D j ^ 2*T (pderiv j (pderiv j F)) := by
  have hi : ray T D (pderiv i F) = C (T (pderiv i F)) := by
    apply ray_const hD
    intro t hu
    rcases mem_insert.mp hu with rfl|ht'
    · rw [hh,map_zero]
    rw [mem_singleton.mp ht',hm,map_zero]
  have ht' : ray T D (pderiv j (pderiv j F)) = C (T (pderiv j (pderiv j F))) := by
    apply ray_const hD
    intro t hu
    rcases mem_insert.mp hu with rfl|ht'
    · rw [MvPolynomial.pderiv_comm,MvPolynomial.pderiv_comm t j,hm,map_zero,map_zero]
    rw [mem_singleton.mp ht',ht,map_zero]
  have hu : ray T D (pderiv j F) = C (T (pderiv j F)) +
      X*C (D j*T (pderiv j (pderiv j F))) := by
    have hz : derivative (ray T D (pderiv j F) - X*C (D j*T (pderiv j (pderiv j F)))) = 0 := by
      rw [derivative_sub,ray_derivative T hD,sum_pair hij,ht',MvPolynomial.pderiv_comm i j,hm,
        map_zero,mul_zero,zero_add,derivative_mul,derivative_X,derivative_C,mul_zero,
        add_zero,one_mul,map_mul,sub_self]
    have he := eq_C_of_derivative_eq_zero hz
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_X,zero_mul,sub_zero,ray_zero] at he
    exact sub_eq_iff_eq_add.mp he
  rw [← ray_one,← ray_zero T D F,add_assoc (eval 0 _)]
  apply affine_eval
  rw [ray_derivative T hD,sum_pair hij,hi,hu]
  simp only [map_mul,map_add,map_pow]
  ring


variable {a m s c k e n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

def half : R := MvPolynomial.C (1/2)

theorem half_mul : half * 2 = 1 := by
  change MvPolynomial.C _ * (2:R) = _
  rw [← map_ofNat (MvPolynomial.C : ℚ →+* R) 2,← map_mul]
  norm_num

theorem pair_free (hi : i ≤ a) (_hj : j ≤ a) (hij : j < i)
    (hh : a < i+j) (ht : a < 3*j) (ho : x.order = a) :
    free {i,j} x.Q = base encode x.Q + C (p i) * base encode (pderiv i x.Q) +
      C (p j)*base encode (pderiv j x.Q) +
      C half * (C (p j)^2 * base encode (pderiv j (pderiv j x.Q))) := by
  have he := two_moves (T := base encode) hij.ne'
    (pay_zero _ (fun _ => 0) (fun _ => 1))
    (quadratic_zero ho (i := i) (j := i) (by omega) hi)
    (quadratic_zero ho hh hi) (cubic_zero ho (by omega) (by omega))
  have hs := congrArg (fun f : R[X] => C half * f) he
  have h2 : C half * (2:R[X]) = 1 := by rw [← map_ofNat C 2,← map_mul,half_mul,map_one]
  simp only [pay,mem_insert,mem_singleton,true_or,or_true,ite_true,Nat.cast_one,map_one,
    one_mul,pow_zero,mul_one,← mul_assoc (C half) 2,h2] at hs
  rw [free]
  rw [mul_add,← mul_assoc (C half) 2,h2,one_mul] at hs
  exact hs

namespace Record
variable (r : Record q)

abbrev marks (e : ℕ) : Finset ℕ := {a-r.b,a-(r.b+e)}
abbrev dataAt (e : ℕ) := entries (r.marks e)
abbrev quad (e : ℕ) := mix (a-(r.b+e)) (a-(r.b+e))

theorem data_formula (hb : LocalBudget a r.b e) (he : 0 < e) (ho : x.order = a) :
    free (r.marks e) x.Q = base encode x.Q +
      C (p (a-r.b)) * base encode (E x r.b) +
      C (p (a-(r.b+e)))*base encode (E x (r.b+e)) +
      C Disjoint.half * (C (p (a-(r.b+e)))^2 *
        base encode (pderiv (a-(r.b+e)) (pderiv (a-(r.b+e)) x.Q))) := by
  have := hb.outer
  rw [E_eq ho,E_eq ho]
  exact pair_free (by omega) (by omega) (by omega) (by omega) hb.third ho

theorem data_coeff (hb : LocalBudget a r.b e) (he : 0 < e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n < k) :
    (r.dataAt e y - r.dataAt e x).coeff n =
      p (a-r.b) * stamp n ((r.slope y - r.slope x).coeff n) +
      p (a-(r.b+e)) * stamp n ((r.B e y - r.B e x).coeff n) +
      Disjoint.half * p (a-(r.b+e))^2 * stamp n ((r.quad e y - r.quad e x).coeff n) := by
  have ht := base_agree encode (q.failure.prefix.qagree q.toPair (by have := q.half; omega) hy hx)
  have hh := X_pow_dvd_iff.mp ht n hn
  rw [map_sub,coeff_sub,sub_eq_zero] at hh
  rw [dataAt,entries,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right,map_sub,r.data_formula hb he (q.maximal _ hy),
    r.data_formula hb he (q.maximal _ hx)]
  simp only [coeff_sub,coeff_add,coeff_C_mul,← map_pow C,hh,stamp,map_sub decode,
    slope,markAt,B,quad,mix]
  simp only [encoded_layer]
  ring

end Record


end StanleyM3.Disjoint
