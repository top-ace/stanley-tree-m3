module
public import StanleyM3.Obstruction.LastInput

/-! Translate by the common zero- and first-order terms before taking
the first two coefficients. The translation parameter Z stays free. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open HighCol (At)
variable {g : Candidates}

namespace Candidates

def common (g : Candidates) := g.f false g.first - row g.lastCost 1 (g.x g.first)
def inputDeriv (g : Candidates) (σ : Bool) := ∑ i, C (g.M σ i) * g.omitAt σ i

theorem common_add (g : Candidates) (σ : Bool) (i : Fin g.m) :
    row g.lastCost 1 (g.branch σ i) + g.common = g.f σ i := by
  rw [common]
  have he : row g.lastCost 1 (g.branch σ i) - row g.lastCost 1 (g.x g.first) =
      g.f σ i - g.f false g.first := g.last_direction.difference (g.left g.first) (g.mem σ i)
  linear_combination he

theorem Peval (g : Candidates) (σ : Bool) (Z : R) :
    (g.P σ).eval Z = ∏ i, (g.f σ i + Z) := by
  simp only [P,eval_prod,eval_add,eval_X,eval_C,add_comm Z]

theorem inputDeriv_eval (g : Candidates) (σ : Bool) (Z : R) :
    (g.inputDeriv σ).eval Z = ∑ i, g.M σ i * ∏ j ∈ g.others i, (g.f σ j + Z) := by
  simp only [inputDeriv,omitAt,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,add_comm Z]

def weighted (g : Candidates) (B : Bool → Fin g.m → R) :=
  (∑ i, B false i * g.W false i) - (∑ i, B true i * g.W true i)

end Candidates

namespace Candidates.Run
variable (u : g.Run g.lastCost)

def input (Z : R) := C u.base + C (g.common + Z)*X
def layerIn (σ : Bool) (i : Fin g.m) (Z : R) := skipCost 1 (u.A σ i + u.input Z)
def productIn (σ : Bool) (Z : R) := ∏ i, u.layerIn σ i Z

theorem input_zero (Z : R) : (u.input Z).coeff 0 = u.base := by
  simp [input]

theorem input_one (Z : R) : (u.input Z).coeff 1 = g.common + Z := by
  simp [input,coeff_C]

theorem layer_zero (σ : Bool) (i : Fin g.m) (Z : R) :
    (u.layerIn σ i Z).coeff 0 = g.f σ i + Z := by
  rw [layerIn,skipCost_coeff,coeff_add,u.input_one,u.A_coeff,← add_assoc,g.common_add]

theorem layer_one (σ : Bool) (i : Fin g.m) (Z : R) :
    (u.layerIn σ i Z).coeff 1 = g.M σ i := by
  rw [layerIn,skipCost_coeff,coeff_add,input,coeff_add,coeff_C,ite_eq_right (by decide),
    coeff_mul_X,coeff_C,ite_eq_right (by decide),add_zero,add_zero]
  rfl

theorem product_zero (σ : Bool) (Z : R) :
    (u.productIn σ Z).coeff 0 = (g.P σ).eval Z := by
  simp only [productIn,product_0,u.layer_zero,g.Peval]

theorem product_one (σ : Bool) (Z : R) :
    (u.productIn σ Z).coeff 1 = (g.inputDeriv σ).eval Z := by
  simp only [productIn,product_1,u.layer_one,u.layer_zero,g.inputDeriv_eval,Candidates.others]

theorem product_expand (σ : Bool) (Z : R) :
    (∏ i, (u.A σ i + u.input Z)) = X^g.m * u.productIn σ Z := by
  have he (i : Fin g.m) : u.A σ i + u.input Z = X^1 * u.layerIn σ i Z := by
    symm
    apply skipCost_restore
    rw [pow_one,X_dvd_iff,coeff_add,u.input_zero,← u.A_zero σ i,coeff_neg,add_neg_cancel]
  rw [prod_congr rfl (fun i _ => he i),prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_one]
  rfl

theorem F_product (Z : R) : u.F.eval (u.input Z) =
    X^g.m * (u.productIn false Z - u.productIn true Z) := by
  rw [u.F_eval,u.product_expand,u.product_expand,mul_sub]

variable {u : g.Run g.lastCost}

theorem matched (ht : u.t = g.m) : g.P false - g.P true = C u.S := by
  apply Polynomial.funext
  intro Z
  have he := (u.book.signal.evaluate (u.input_zero Z)).coeff
  change (u.F.eval _).coeff u.t = (u.F.eval (C u.base)).coeff u.t at he
  rw [u.F_value,u.F_product,ht,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_sub,u.product_zero,u.product_zero] at he
  rw [eval_sub,eval_C,he]

theorem increment (ht : u.t = g.m) (Z : R) :
    (g.inputDeriv false - g.inputDeriv true).eval Z -
      (g.inputDeriv false - g.inputDeriv true).eval 0 = Z * u.Tdot := by
  have he : X^1 ∣ u.input Z - u.input 0 := by
    rw [pow_one,X_dvd_iff,coeff_sub,u.input_zero,u.input_zero,sub_self]
  have hh := (eval_increment u.book.signal.dvd (u.input_zero Z) (u.input_zero 0) he).coeff
  change (u.F.eval _ - u.F.eval _).coeff _ = _ at hh
  rw [u.F_deriv,u.input_one,u.input_one,add_zero,add_sub_cancel_left,
    u.F_product,u.F_product,← mul_sub,ht,Nat.add_comm,coeff_X_pow_mul,
    coeff_sub,coeff_sub,coeff_sub,u.product_one,u.product_one,u.product_one,u.product_one] at hh
  rw [eval_sub,eval_sub,hh]

theorem derivative_eq (ht : u.t = g.m) : u.Tdot = g.weighted g.M := by
  let G := g.inputDeriv false - g.inputDeriv true
  have hg : G - C (G.eval 0) = X * C u.Tdot := by
    apply Polynomial.funext
    intro Z
    rw [eval_sub,eval_C,eval_mul,eval_C,eval_X]
    exact increment ht Z
  have he := congrArg (fun f : R[X] => f.coeff 1) hg
  change (_ - _ : R[X]).coeff 1 = _ at he
  rw [coeff_sub,coeff_C,ite_eq_right (by decide),sub_zero,coeff_mul_C,coeff_X_one,one_mul] at he
  simp only [G,coeff_sub,Candidates.inputDeriv,finsetSum_coeff,coeff_C_mul] at he
  exact he.symm

end Candidates.Run
end StanleyM3.Obstruction
