module
public import StanleyM3.Cross.Normalize

/-! Evaluating in a rational parameter commutes with taking a weight.
This lets the first differing product layer be calculated by the ordinary
product rule, without inverting differences between roots. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (WeightAt scalar focus)
variable {ι : Type} [DecidableEq ι] {n d e : ℕ}
  {P Q A B : R[X]} {S : Finset ι}
  {f g u v : ι → R[X]} {r : ι → ℕ}

def OnLayer (P : R[X]) (n : ℕ) (A : R[X]) : Prop :=
  ∀ q : ℚ, WeightAt (P.eval (scalar q)) n (A.eval (scalar q))

theorem OnLayer.at_focus (h : OnLayer P n A) : focus n P = A := by
  apply Pairing.scalar_ext
  intro q
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar q),(h q).value]

theorem OnLayer.below (h : OnLayer P n A) (hd : d < n) : focus d P = 0 := by
  apply Pairing.scalar_ext
  intro q
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar q),eval_zero]
  exact layers_agree (h q).low hd

theorem OnLayer.up (hh : ∀ d < n, focus d P = 0) : OnLayer P n (focus n P) := by
  intro q
  refine ⟨agree_zero.mpr (fun d hd => ?_),?_⟩
  · rw [← Pairing.focus_eval _ _ (Pairing.pure_scalar q),hh d hd,eval_zero]
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar q)]

theorem OnLayer.add (h : OnLayer P n A) (g : OnLayer Q n B) :
    OnLayer (P+Q) n (A+B) := by
  intro q
  rw [eval_add,eval_add]
  exact (h q).add (g q)

theorem OnLayer.sub (h : OnLayer P n A) (g : OnLayer Q n B) :
    OnLayer (P-Q) n (A-B) := by
  intro q
  rw [eval_sub,eval_sub]
  exact (h q).sub (g q)

theorem OnLayer.mul (h : OnLayer P n A) (g : OnLayer Q d B) :
    OnLayer (P*Q) (n+d) (A*B) := by
  intro q
  rw [eval_mul,eval_mul]
  exact (h q).mul (g q)

omit [DecidableEq ι] in
theorem on_prod (h : ∀ i ∈ S, OnLayer (f i) (r i) (u i)) :
    OnLayer (∏ i ∈ S, f i) (∑ i ∈ S, r i) (∏ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro q
    simp
    exact ⟨fun _ h => by omega,by simp [layer]⟩
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem response_insert {i : ι} (hi : i ∉ S) (u v : ι → R[X]) :
    (∑ j ∈ insert i S,v j * ∏ k ∈ (insert i S).erase j, u k) =
      v i*(∏ k ∈ S,u k)+ u i*(∑ j ∈ S,v j * ∏ k ∈ S.erase j,u k) := by
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have he : i ≠ j := by rintro rfl;contradiction
  rw [erase_insert_of_ne he,prod_insert (by simp [hi])]
  ring

theorem on_response (hf : ∀ i ∈ S, OnLayer (f i) (r i) (u i))
    (hg : ∀ i ∈ S, OnLayer (g i) (r i) (u i))
    (hd : ∀ i ∈ S, OnLayer (f i - g i) (r i+e) (v i)) :
    OnLayer ((∏ i ∈ S,f i)-(∏ i ∈ S,g i)) ((∑ i ∈ S,r i)+e)
      (∑ i ∈ S,v i * ∏ j ∈ S.erase i, u j) := by
  induction S using Finset.induction_on with
  | empty =>
    intro q
    simp
    exact WeightAt.zero e
  | @insert i S hi ih =>
    have hm := mem_insert_self i S
    have hf' (j) (hj : j ∈ S) := hf j (mem_insert_of_mem hj)
    have hg' (j) (hj : j ∈ S) := hg j (mem_insert_of_mem hj)
    have h₁ := (hd i hm).mul (on_prod hf')
    have h₂ := (hg i hm).mul (ih hf' hg' (fun j hj => hd j (mem_insert_of_mem hj)))
    rw [add_right_comm (r i) e,add_assoc] at h₁
    rw [prod_insert hi,prod_insert hi,sum_insert hi,response_insert hi,add_assoc]
    rw [show f i*(∏ j ∈ S,f j) - g i*(∏ j ∈ S,g j) =
      (f i-g i)*(∏ j ∈ S,f j) + g i*((∏ j ∈ S,f j)-(∏ j ∈ S,g j)) by ring]
    exact h₁.add h₂

end StanleyM3.Cross
