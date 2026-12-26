module
public import StanleyM3.Obstruction.AtPair

/-! A total-degree bound at P = 1. Only the U² term of each
quadratic row can meet the top diagonal. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate

variable {g : Candidates} {m n : ℕ} {F G : ℚ[X][Y]}

def Total (m : ℕ) (F : ℚ[X][Y]) : Prop :=
  ∀ i j : ℕ, m < i+j → (F.coeff i).coeff j = 0

theorem Total.add (hf : Total m F) (hg : Total m G) : Total m (F+G) :=
  fun i j h => by rw [coeff_add,coeff_add,hf _ _ h,hg _ _ h,zero_add]

theorem Total.sub (hf : Total m F) (hg : Total m G) : Total m (F-G) :=
  fun i j h => by rw [coeff_sub,coeff_sub,hf _ _ h,hg _ _ h,sub_zero]

theorem Total.sum {ι : Type} (s : Finset ι) {f : ι → ℚ[X][Y]}
    (h : ∀ i ∈ s, Total m (f i)) : Total m (∑ i ∈ s, f i) := by
  intro i j hj
  rw [finsetSum_coeff,finsetSum_coeff]
  exact sum_eq_zero fun x hx => h x hx _ _ hj

theorem Total.mul (hf : Total m F) (hg : Total n G) : Total (m+n) (F*G) := by
  intro i j hj
  rw [coeff_mul,finsetSum_coeff]
  refine sum_eq_zero fun a ha => ?_
  rw [coeff_mul]
  refine sum_eq_zero fun b hb => ?_
  have he := mem_antidiagonal.mp ha
  have he' := mem_antidiagonal.mp hb
  rcases show m < a.1+b.1 ∨ n < a.2+b.2 by omega with hm|hn
  · rw [hf _ _ hm,zero_mul]
  rw [hg _ _ hn,mul_zero]

theorem Total.one : Total 0 1 := by
  intro i j hj
  rw [coeff_one]
  split
  · rw [coeff_one,ite_eq_right (by omega)]
  rw [coeff_zero]

theorem Total.prod {ι : Type} (s : Finset ι) {f : ι → ℚ[X][Y]}
    (h : ∀ i, Total 1 (f i)) : Total s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty]; exact Total.one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.add_comm]
    exact (h i).mul ih

theorem Total.linear (a b : ℚ) : Total 1 (C (C a)*Y + C (C b * X)) := by
  intro i j hj
  rw [coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_add]
  simp only [mul_ite,mul_one,mul_zero]
  split_ifs <;> simp only [coeff_zero,coeff_C,coeff_C_mul,coeff_X] <;>
    (try split_ifs) <;> first | omega | ring

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem total_f (σ : Bool) (i : Fin g.m) : Total 1 (atPair u.w (g.f σ i)) := by
  rw [u.pair_f]; exact Total.linear _ _

theorem total_W (σ : Bool) (i : Fin g.m) : Total (g.n+1) (atPair u.w (g.W σ i)) := by
  rw [g.W_sum,map_sum]
  apply Total.sum
  intro j hj
  rw [map_prod]
  have he := Total.prod ((g.others i).erase j) (u.total_f σ)
  rw [card_erase_of_mem hj,g.card_others] at he
  exact he

theorem total_M (σ : Bool) (i : Fin g.m) : Total 1
    (atPair u.w (g.M σ i) - C (C (pairAt g.r g.r (g.branch σ i))) * Y^2) := by
  intro j k hk
  rw [coeff_sub,coeff_C_mul_X_pow]
  by_cases he : j = 2
  · rw [he,ite_eq_left rfl,u.pair_M_top,sub_self,coeff_zero]
  rw [ite_eq_right he,sub_zero,u.pair_M_coeff]
  split
  · rw [coeff_C,ite_eq_right (by omega)]
  rw [coeff_zero]

theorem total_side (σ : Bool) : Total (g.n+2)
    ((∑ i, atPair u.w (g.M σ i) * atPair u.w (g.W σ i)) -
      Y^2 * ∑ i, atPair u.w (g.cell (pairAt g.r g.r) σ i) * atPair u.w (g.W σ i)) := by
  rw [mul_sum,← sum_sub_distrib]
  apply Total.sum
  intro i _
  rw [← mul_assoc,← sub_mul,Candidates.cell,atPair_rat,mul_comm (Y^2:ℚ[X][Y])]
  have he := (u.total_M σ i).mul (u.total_W σ i)
  rw [Nat.add_comm] at he
  exact he

theorem total_T (ht : u.t = g.m) : Total (g.n+2)
    (atPair u.w u.Tdot - Y^2 * atPair u.w (g.L (pairAt g.r g.r))) := by
  rw [derivative_eq ht,Candidates.L,Candidates.weighted,Candidates.weighted]
  simp only [map_sub,map_sum,map_mul,mul_sub]
  rw [sub_sub_sub_comm]
  exact (u.total_side false).sub (u.total_side true)

end Candidates.Run

namespace Candidates.Run
variable (u : g.Run g.lastCost)

/-- The leading diagonal in the U expansion is governed entirely by
the second U derivative of the leading product. -/
theorem pair_ratio (ht : u.t = g.m) (j d : ℕ) (hd : g.n+3 ≤ j+2+d) :
    (2:ℚ) * ((g.n+2:ℕ):ℚ) * (((atPair u.w u.Tdot).coeff (j+2)).coeff d) =
      -(((atPair u.w u.S).coeff (j+2)).coeff d * (j+2:ℕ) * (j+1:ℕ)) := by
  have he := u.total_T ht (j+2) d hd
  rw [coeff_sub,coeff_X_pow_mul,coeff_sub,sub_eq_zero] at he
  rw [he]
  have hh := congrArg (fun P : ℚ[X][Y] => (P.coeff j).coeff d) (u.pair_L_diagonal ht)
  change (((2:ℚ[X][Y]) * _ * _).coeff j).coeff d =
    ((-derivative (derivative (atPair u.w u.S))).coeff j).coeff d at hh
  rw [mul_assoc,two_mul,coeff_add,coeff_natCast_mul,coeff_neg,coeff_derivative,coeff_derivative,
    coeff_add,coeff_natCast_mul,coeff_neg,← Nat.cast_succ,← Nat.cast_succ,coeff_mul_natCast,coeff_mul_natCast,← two_mul,← mul_assoc] at hh
  exact hh

theorem pair_degree (ht : u.t = g.m) (j d : ℕ) (hd : g.n+3 = j+2+d)
    (hs : ((atPair u.w u.S).coeff (j+2)).natDegree ≤ d) :
    ((atPair u.w u.Tdot).coeff (j+2)).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have he := u.pair_ratio ht j i (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (hs.trans_lt hi),zero_mul,zero_mul,neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

end Candidates.Run


end StanleyM3.Obstruction
