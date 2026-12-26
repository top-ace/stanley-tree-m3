module
public import StanleyM3.Obstruction.Jets

/-! Branch lists indexed by the common labels. The two evaluations
at each label have the same signed diagonal factor. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (cost tailQ origin mark core part)
open MvPolynomial (pderiv)
open HighCol (scaled At)

namespace Candidates
variable (g : Candidates)

def branch (σ : Bool) (i : Fin g.m) := if σ then g.y i else g.x i
theorem mem (σ : Bool) (i : Fin g.m) : g.branch σ i ∈ g.B := by
  cases σ
  · exact g.left i
  exact g.right i

theorem order (σ : Bool) (i : Fin g.m) : (g.branch σ i).order = g.a :=
  g.cmp.maximal _ (g.mem σ i)

abbrev others (i : Fin g.m) := (univ : Finset (Fin g.m)).erase i
theorem card_others (i : Fin g.m) : (g.others i).card = g.n+2 := by
  rw [others,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have := g.three
  unfold n
  omega

theorem other {i j : Fin g.m} (hj : j ∈ g.others i) : g.b j-g.b i ≠ 0 :=
  sub_ne_zero.mpr fun e => (mem_erase.mp hj).1 (g.b_inj e)

end Candidates

theorem indexed_factors {m : ℕ} {l : Multiset RTree} {x : Fin m → RTree}
    (h : univ.val.map x = l) (d : ℕ → ℕ) :
    HighCol.factors (scaled (cost d)) l =
      ∏ i : Fin m, (X + C (cost d (tailQ (x i)))) := by
  rw [← h,HighCol.factors,Multiset.map_map]; rfl

namespace Candidates.Run
variable {g : Candidates} {d : ℕ → ℕ} (u : g.Run d)

abbrev A (_u : g.Run d) (σ : Bool) (i : Fin g.m) := cost d (tailQ (g.branch σ i))
abbrev F (_u : g.Run d) : R[X][X] := (mark g.a (core g.l g.h)).map (cost d).toRingHom
abbrev base : R := -origin g.a g.k u.eps
abbrev S := u.atRoot u.output
abbrev Tdot := u.atRoot (pderiv g.a u.output)

theorem A_coeff (σ : Bool) (i : Fin g.m) (t : ℕ) :
    (u.A σ i).coeff t = row d t (g.branch σ i) := rfl

theorem A_zero (σ : Bool) (i : Fin g.m) : (-u.A σ i).coeff 0 = u.base := by
  rw [coeff_neg]
  exact congrArg Neg.neg (u.book.large _ (g.mem σ i))

theorem F_value : (u.F.eval (C u.base)).coeff u.t = u.S :=
  M3.part_evaluation u.book.free.x (by rw [base,map_neg,u.book.free.fixed_origin,map_neg]) _ _

theorem F_deriv : ((derivative u.F).eval (C u.base)).coeff u.t = u.Tdot := by
  rw [F,derivative_map,← M3.mark_deriv,
    M3.part_evaluation u.book.free.x (by rw [base,map_neg,u.book.free.fixed_origin,map_neg])]
  unfold Tdot output
  rw [pd_part,u.book.free.x,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  rfl

theorem F_ne : u.S ≠ 0 := u.book.nonzero

theorem F_at (σ : Bool) (i : Fin g.m) : At (u.F.eval (-u.A σ i)) u.t u.S := by
  rw [← u.F_value]
  exact u.book.signal.evaluate (u.A_zero σ i)

theorem F_prod : u.F =
    (∏ i, (X+C (u.A false i))) - ∏ i, (X+C (u.A true i)) := by
  rw [F,core,map_sub,Polynomial.map_sub,HighCol.factor_image _ g.cmp.left,
    HighCol.factor_image _ g.cmp.right,indexed_factors g.paired.left,indexed_factors g.paired.right]
  rfl

theorem F_eval (U : R[X]) : u.F.eval U =
    (∏ i, (u.A false i+U)) - ∏ i, (u.A true i+U) := by
  simp only [u.F_prod,eval_sub,eval_prod,eval_add,eval_X,eval_C,add_comm U]

theorem F_cross (σ : Bool) (i : Fin g.m) :
    u.F.eval (-u.A σ i) = (u.A false i - u.A true i) *
      ∏ j ∈ g.others i, (u.A (!σ) j - u.A σ i) := by
  rw [u.F_eval]
  simp only [← sub_eq_add_neg]
  rw [← mul_prod_erase _ (fun j => u.A false j - u.A σ i) (mem_univ i),
    ← mul_prod_erase _ (fun j => u.A true j - u.A σ i) (mem_univ i)]
  cases σ <;> simp only [sub_self,zero_mul,zero_sub,sub_zero,Bool.not_true,Bool.not_false]
  unfold others
  ring

theorem F_increment (σ τ : Bool) (i j : Fin g.m) {e : ℕ}
    (he : X^e ∣ u.A τ j - u.A σ i) :
    At (u.F.eval (-u.A σ i) - u.F.eval (-u.A τ j)) (u.t+e)
      ((row d e (g.branch τ j) - row d e (g.branch σ i)) * u.Tdot) := by
  have hh : X^e ∣ -u.A σ i - -u.A τ j := by rw [neg_sub_neg]; exact he
  have h := eval_increment u.book.signal.dvd (u.A_zero σ i) (u.A_zero τ j) hh
  rw [coeff_neg,coeff_neg,neg_sub_neg,u.F_deriv] at h
  exact h

end Candidates.Run
end StanleyM3.Obstruction
