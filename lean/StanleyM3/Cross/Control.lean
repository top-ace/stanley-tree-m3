module
public import StanleyM3.Cross.Base

/-! Precision for a polynomial and a single directional derivative.
The derivative precision may exceed the original one when the variation
vanishes to positive order on each input. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Pairing (CostLow Op)
variable {p' n r d w : ℕ} {D : Op} {f : ℕ → ℕ}
  {F G A B : R}

variable {a m k : ℕ}

structure Action (a r : ℕ) (D : Op) : Prop where
  leibniz : ∀ F G, D (F*G) = D F * G + F * D G
  top : ∀ F, D (pderiv a F) = pderiv a (D F)
  mark : ∀ F, D (pderiv r F) = pderiv r (D F)

theorem Action.atom (a r d : ℕ) : Action a r (Pairing.part d) :=
  ⟨fun _ _ => pderiv_mul ..,fun _ => MvPolynomial.pderiv_comm ..,
    fun _ => MvPolynomial.pderiv_comm ..⟩

theorem Action.zero (a r : ℕ) : Action a r 0 := by
  constructor <;> intros <;> simp

theorem Action.sub {E : Op} (h : Action a r D) (g : Action a r E) : Action a r (D-E) := by
  constructor
  · intro F G
    simp only [LinearMap.sub_apply,h.leibniz,g.leibniz];ring
  · intro F
    rw [LinearMap.sub_apply,LinearMap.sub_apply,h.top,g.top,map_sub]
  intro F
  rw [LinearMap.sub_apply,LinearMap.sub_apply,h.mark,g.mark,map_sub]

theorem Action.mul (h : Action a r D) (ha : pderiv a A=0) (hr : pderiv r A=0) :
    Action a r (A • D) := by
  constructor
  · intro F G
    simp only [LinearMap.smul_apply,smul_eq_mul,h.leibniz];ring
  · intro F
    simp only [LinearMap.smul_apply,smul_eq_mul,h.top,pderiv_mul,ha,zero_mul,zero_add]
  intro F
  simp only [LinearMap.smul_apply,smul_eq_mul,h.mark,pderiv_mul,hr,zero_mul,zero_add]

theorem Action.one (h : Action a r D) : D 1 = 0 := by
  have he := h.leibniz 1 1
  simp at he
  exact he

theorem Action.top_pow (h : Action a r D) (n : ℕ) (F : R) :
    D (pd a n F) = pd a n (D F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pd_succ,h.top,ih,pd_succ]

theorem Action.nat (h : Action a r D) (n : ℕ) : D n = 0 := by
  simpa only [nsmul_eq_mul,mul_one,h.one,mul_zero] using map_nsmul D n (1:R)

theorem Action.neg_one (h : Action a r D) (n : ℕ) : D ((-1)^n) = 0 := by
  rcases neg_one_pow_eq_or R n with he|he
  · rw [he,h.one]
  rw [he,map_neg,h.one,neg_zero]

theorem low_zero (f : ℕ → ℕ) (n : ℕ) : CostLow f n 0 := by simp [CostLow]

structure Control (f : ℕ → ℕ) (D : Op) (w n p' : ℕ) (F G : R) : Prop where
  value : CostLow f w (F-G)
  dir : CostLow f n (D F-D G)
  left : CostLow f p' (D F)
  right : CostLow f p' (D G)

theorem Control.refl (h : CostLow f p' (D F)) (w n : ℕ) : Control f D w n p' F F :=
  ⟨by rw [sub_self];exact low_zero _ _,by rw [sub_self];exact low_zero _ _,h,h⟩

theorem Control.const (h : D F=0) (f : ℕ → ℕ) (w n p' : ℕ) : Control f D w n p' F F :=
  Control.refl (by rw [h];exact low_zero _ _) _ _

theorem Control.add (h : Control f D w n p' F G) (g : Control f D w n p' A B) :
    Control f D w n p' (F+A) (G+B) := by
  constructor
  · rw [add_sub_add_comm];exact h.value.add g.value
  · rw [map_add,map_add,add_sub_add_comm];exact h.dir.add g.dir
  · rw [map_add];exact h.left.add g.left
  rw [map_add];exact h.right.add g.right

theorem Control.sub (h : Control f D w n p' F G) (g : Control f D w n p' A B) :
    Control f D w n p' (F-A) (G-B) := by
  constructor
  · rw [sub_sub_sub_comm];exact h.value.sub g.value
  · rw [map_sub,map_sub,sub_sub_sub_comm];exact h.dir.sub g.dir
  · rw [map_sub];exact h.left.sub g.left
  rw [map_sub];exact h.right.sub g.right

theorem low_right (h : CostLow f n F) (A : R) : CostLow f n (F*A) := by
  rw [mul_comm];exact h.left _

theorem low_apply (h : Action a r D) (h₁ : CostLow f n (D F)) (h₂ : CostLow f n (D G)) :
    CostLow f n (D (F*G)) := by
  rw [h.leibniz]
  exact (low_right h₁ _).add (h₂.left _)

theorem Control.mul (h : Control f D w n p' F G) (g : Control f D w n p' A B)
    (hD : Action a r D) (hn : n ≤ w+p') :
    Control f D w n p' (F*A) (G*B) := by
  refine ⟨?_,?_,low_apply hD h.left g.left,low_apply hD h.right g.right⟩
  · rw [show F*A-G*B=(F-G)*A+G*(A-B) by ring]
    exact (low_right h.value _).add (g.value.left _)
  rw [hD.leibniz,hD.leibniz,
    show D F * A + F * D A - (D G * B + G * D B) =
      (D F-D G)*A+(A-B)*D G+((F-G)*D A+G*(D A-D B)) by ring]
  exact ((low_right h.dir _).add ((g.value.mul h.right).mono hn)).add
    (((h.value.mul g.left).mono hn).add (g.dir.left _))

theorem Control.sum {ι : Type} (S : Finset ι) {P Q : ι → R}
    (h : ∀ i ∈ S, Control f D w n p' (P i) (Q i)) :
    Control f D w n p' (∑ i ∈ S,P i) (∑ i ∈ S,Q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Control.const (map_zero _) _ _ _ _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem Control.pd (h : Control f D w n p' F G) (hD : Action a r D) (hf : f a=0) (i : ℕ) :
    Control f D w n p' (M3.pd a i F) (M3.pd a i G) := by
  constructor
  · rw [← pd_sub];exact zero_cost_pd hf h.value _
  · rw [hD.top_pow,hD.top_pow,← pd_sub];exact zero_cost_pd hf h.dir _
  · rw [hD.top_pow];exact zero_cost_pd hf h.left _
  rw [hD.top_pow];exact zero_cost_pd hf h.right _

theorem Control.pderiv (h : Control f D w n p' F G) (hD : Action a r D) (hf : f r=0) :
    Control f D w n p' (MvPolynomial.pderiv r F) (MvPolynomial.pderiv r G) := by
  constructor
  · rw [← map_sub];simpa only [hf,Nat.sub_zero] using h.value.pd r
  · rw [hD.mark,hD.mark,← map_sub];simpa only [hf,Nat.sub_zero] using h.dir.pd r
  · rw [hD.mark];simpa only [hf,Nat.sub_zero] using h.left.pd r
  rw [hD.mark];simpa only [hf,Nat.sub_zero] using h.right.pd r

theorem Control.drop (hd : 0 < d)
    (h : Control f D w n p' (d • F) (d • G)) : Control f D w n p' F G := by
  rcases h with ⟨h,g,h₁,h₂⟩
  rw [← smul_sub,nsmul_eq_mul] at h
  rw [map_nsmul,map_nsmul,← smul_sub,nsmul_eq_mul] at g
  rw [map_nsmul,nsmul_eq_mul] at h₁ h₂
  exact ⟨drop_const hd h,drop_const hd g,drop_const hd h₁,drop_const hd h₂⟩

end StanleyM3.Cross
