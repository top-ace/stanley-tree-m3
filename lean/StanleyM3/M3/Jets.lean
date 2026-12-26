module
public import StanleyM3.M3.FullMarks
public import Mathlib.RingTheory.Ideal.Quotient.Operations
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)

abbrev truncation (n : ℕ) := Ideal.span ({(X:R[X])^n} : Set R[X])
abbrev Jet (n : ℕ) := R[X] ⧸ truncation n
def jet (n : ℕ) : R →ₐ[ℚ] Jet n := (Ideal.Quotient.mkₐ ℚ _).comp wt

theorem jet_eq : jet n F = jet n G ↔ Agree n F G := by
  change Ideal.Quotient.mk (truncation n) (wt F) = Ideal.Quotient.mk (truncation n) (wt G) ↔ _
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,agree_iff,map_sub]

theorem jet_zero : jet n F = 0 ↔ Agree n F 0 := by rw [← jet_eq,map_zero]

theorem Agree.pow_zero (h : Agree d F 0) (k : ℕ) : Agree (k*d) (F^k) 0 := by
  induction k with
  | zero => intro i hi;omega
  | succ k ih => rw [Nat.succ_mul,pow_succ];exact ih.vanish_mul h

theorem jet_unit (h : layer F 0 = 1) (n : ℕ) : IsUnit (jet n F) := by
  have he : Agree 1 (F-1) 0 := by
    rw [agree_sub];intro i hi
    rw [show i=0 by omega,h];simp [layer]
  have hn : IsNilpotent (jet n F-1) := by
    refine ⟨n,?_⟩
    rw [← map_one (jet n),← map_sub,← map_pow,jet_zero]
    simpa using he.pow_zero n
  simpa using hn.isUnit_one_add

theorem jQ (n : ℕ) (x : RTree) : IsUnit (jet n x.Q) := jet_unit (bounds x).2 n
theorem jforest (n : ℕ) (l : Multiset RTree) : IsUnit (jet n (forest l)) :=
  jet_unit (forest_bound l).2 n

def invQ (n : ℕ) (x : RTree) := Ring.inverse (jet n x.Q)

@[simp] theorem invQ_mul (n : ℕ) (x : RTree) : invQ n x * jet n x.Q = 1 :=
  Ring.inverse_mul_cancel _ (jQ n x)

@[simp] theorem mul_invQ (n : ℕ) (x : RTree) : jet n x.Q * invQ n x = 1 :=
  Ring.mul_inverse_cancel _ (jQ n x)

theorem Layers.qagree (q : Pair a m s l h u v) (hd : d ≤ a) (hp : Layers (l+h) d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) : Agree d x.Q y.Q := by
  have e (w : RTree) (hw : w ∈ l+h) : Agree d w.Q w.P := by
    intro i hi
    rw [layer,wt_Q,coeff_add,coeff_C_mul_X_pow,q.maximal w hw,
      ite_eq_right (show i ≠ a by omega),add_zero];rfl
  exact (e x hx).trans ((show Agree d x.P y.P from fun i hi => hp i hi x hx y hy).trans
    (e y hy).symm)

theorem inv_step (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d) :
    (jet n y.Q * invQ n x - 1)^k = 0 := by
  have e : jet n y.Q * invQ n x - 1 = jet n (y.Q-x.Q) * invQ n x := by
    rw [map_sub,sub_mul (jet n y.Q) (jet n x.Q) (invQ n x),mul_invQ]
  rw [e,mul_pow (jet n (y.Q-x.Q)) (invQ n x) k,← map_pow,jet_zero.mpr (((agree_sub.mpr h.symm).pow_zero k).mono hn),zero_mul (invQ n x^k)]

theorem inv_step_weighted (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d+1)
    (hc : layer F 0 = 0) :
    (jet n y.Q * invQ n x - 1)^k * jet n F = 0 := by
  have e : jet n y.Q * invQ n x - 1 = jet n (y.Q-x.Q) * invQ n x := by
    rw [map_sub,sub_mul (jet n y.Q) (jet n x.Q) (invQ n x),mul_invQ]
  have hf : Agree 1 F 0 := agree_zero.mpr fun i hi => by rw [show i=0 by omega,hc]
  have hh := (((agree_sub.mpr h.symm).pow_zero k).vanish_mul hf).mono hn
  rw [e,mul_pow (jet n (y.Q-x.Q)) (invQ n x) k,mul_right_comm _ (invQ n x ^ k) (jet n F),← map_pow,← map_mul,jet_zero.mpr hh,zero_mul (invQ n x^k)]

end StanleyM3.M3
