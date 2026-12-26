module
public import StanleyM3.Cross.Control
public import StanleyM3.Pairing.Stable

/-! Newton identities with control on one additional derivative. -/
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

open Finset
open Moments (elem power)
variable {a m k j s : ℕ} {l h : Multiset RTree}
  {x y : Fin m → RTree} {X' Y' : Fin m → R}

theorem pd_elem (ha : ∀ z ∈ l,z.order=a) (hx : univ.val.map x=l)
    (hp : 0<a) (hj : j ≤ m) :
    pd a (m-j) (forest l) = (m-j).factorial • elem (fun i => (x i).Q) j := by
  have hd : Pairing.Direction a 0 (fun _ => 0) (Pairing.part a) :=
    Pairing.Direction.free hp le_rfl (by omega) rfl
  have hc : l.card=m := by rw [← hx,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  rw [← Pairing.part_pow,Pairing.pencil_coeff (f:=fun _ => 1) hd ha
    (fun x hz => top_deriv (ha x hz)),Pairing.pencil,Pairing.lin_sel _ _ (by omega),hc,
    Nat.sub_sub_self hj]
  exact congrArg ((m-j).factorial • ·) (Pairing.elem_sel (RingHom.id R) hx Q hj).symm

theorem Control.elementary (h₀ : Control f D w n p' (forest l) (forest h))
    (ha : ∀ z ∈ l+h,z.order=a) (p₀ : Aligned k l h x y) (hp : 0<a)
    (hD : Action a r D) (hf : f a=0) (j : ℕ) :
    Control f D w n p' (elem (fun i => (x i).Q) j) (elem (fun i => (y i).Q) j) := by
  by_cases hj : j ≤ m
  · have he := h₀.pd hD hf (m-j)
    rw [pd_elem (fun z hz => ha _ (Multiset.mem_add.mpr (.inl hz))) p₀.left hp hj,
      pd_elem (fun z hz => ha _ (Multiset.mem_add.mpr (.inr hz))) p₀.right hp hj] at he
    exact he.drop (Nat.factorial_pos _)
  rw [Moments.elem_vanish _ (by simp;omega),Moments.elem_vanish _ (by simp;omega)]
  exact Control.const (map_zero _) _ _ _ _

theorem Control.newton (h₀ : ∀ j,Control f D w n p' (elem X' j) (elem Y' j))
    (hD : Action a r D) (hn : n ≤ w+p') (j : ℕ) :
    Control f D w n p' (power X' j) (power Y' j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j.eq_zero_or_pos with rfl|hj
    · rw [Moments.power_zero,Moments.power_zero]
      exact Control.const (hD.nat _) _ _ _ _
    rw [Moments.newton_power X' hj,Moments.newton_power Y' hj]
    apply Control.sub
    · exact (((Control.const (hD.neg_one _) _ _ _ _).mul (Control.const (hD.nat _) _ _ _ _)
        hD hn).mul (h₀ _) hD hn)
    apply Control.sum
    intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    have := mem_antidiagonal.mp h₁
    have := h₂.1
    exact (((Control.const (hD.neg_one _) _ _ _ _).mul (h₀ _) hD hn).mul
      (ih b.2 (by omega)) hD hn)

def rawPower (x : Fin m → RTree) (r j t : ℕ) := ∑ i, (x i).Q^j * (slope r (x i))^t

theorem raw_step (hx : ∀ i,(x i).order=a) (hr : a < 2*r) (j t : ℕ) :
    pderiv r (rawPower x r (j+1) t) = (j+1:ℕ) • rawPower x r j (t+1) := by
  rw [rawPower,rawPower,map_sum,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [pderiv_mul,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_pow,slope_const (hx i) hr,
    mul_zero,mul_zero,add_zero,Nat.add_sub_cancel,nsmul_eq_mul,pow_succ',slope]
  ring

theorem Control.raw (h₀ : ∀ j, Control f D w n p' (power (fun i => (x i).Q) j)
      (power (fun i => (y i).Q) j))
    (hD : Action a r D) (hr : a < 2*r) (hf : f r=0)
    (hx : ∀ i,(x i).order=a) (hy : ∀ i,(y i).order=a) (j t : ℕ) :
    Control f D w n p' (rawPower x r j t) (rawPower y r j t) := by
  induction t generalizing j with
  | zero => simpa only [rawPower,power,pow_zero,mul_one] using h₀ j
  | succ t ih =>
    have hh := (ih (j+1)).pderiv hD hf
    rw [raw_step hx hr,raw_step hy hr] at hh
    exact hh.drop (Nat.succ_pos _)

end StanleyM3.Cross
