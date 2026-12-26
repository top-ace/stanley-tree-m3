module
public import StanleyM3.Shared.FirstPower

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem adjacent {P : K[X]} (hn : P ≠ 0) (hr : (taylor (-1) P).coeff 0 = 0)
    (hw : ∀ r i, P.coeff r ≠ 0 → P.coeff i ≠ 0 → i ≤ r+1) :
    ∃ r, P.coeff r ≠ 0 ∧ P.coeff (r+1) ≠ 0 ∧ (taylor (-1) P).coeff 1 ≠ 0 ∧
      P = (1+X)*(C (P.coeff r)*X^r) := by
  let d := P.natTrailingDegree
  have h₀ : P.coeff d ≠ 0 := trailingCoeff_ne_zero.mpr hn
  have e : P = C (P.coeff d)*X^d + C (P.coeff (d+1))*X^(d+1) := by
    ext i : 2
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · next hi => rw [hi,ite_eq_right (by omega),add_zero]
    next h =>
      split
      · next hi => rw [hi,zero_add]
      next hi =>
        rw [zero_add]
        by_contra h'
        have := hw _ _ h₀ h'
        have hle : d ≤ i := natTrailingDegree_le_of_ne_zero h'
        omega
  have he : P.coeff (d+1) = P.coeff d := by
    have hh : P.eval (-1) = 0 := by
      rwa [coeff_zero_eq_eval_zero,taylor_eval,zero_add] at hr
    conv_lhs at hh => rw [e,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X]
    apply mul_right_cancel₀ (pow_ne_zero d (neg_ne_zero.mpr (one_ne_zero (α:=K))))
    linear_combination -hh
  have eq : P = (1+X)*(C (P.coeff d)*X^d) := by
    rw [he] at e
    exact e.trans (by ring)
  refine ⟨d,h₀,he ▸ h₀,?_,eq⟩
  rw [eq,taylor_mul,map_add,taylor_one,taylor_X,map_neg (C : K →+* K[X]),map_one (C : K →+* K[X]),
    show (1:K[X])+(X+-1)=X by ring,taylor_mul,taylor_C,taylor_X_pow,coeff_X_mul,
    coeff_C_mul,coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_X,eval_C,zero_add]
  exact mul_ne_zero h₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

namespace Initial
variable [CharZero K] (w : Initial g φ z n j)
include w

theorem narrow : ∀ r i, (g.leading φ n j).coeff r ≠ 0 → (g.leading φ n j).coeff i ≠ 0 →
    i ≤ r+1 := by
  intro r i hr hi
  have hl : (m-1)*a+s < n+(j+r)*a+j*k := lt_of_not_ge (fun h => hr (g.window.low φ h))
  have hu : n+(j+i)*a ≤ m*a := le_of_not_gt (fun h => hi (grid_high φ g h))
  have hw := (Nat.mul_le_mul_right k (w.short_index.le.trans w.few.le)).trans_lt g.narrow
  have he : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  by_contra! hn
  have hh := Nat.mul_le_mul_right a (show j+r+2 ≤ j+i by omega)
  rw [Nat.add_mul (j+r) 2] at hh
  omega

theorem two : ∃ r, (g.leading φ n j).coeff r ≠ 0 ∧
    (g.leading φ n j).coeff (r+1) ≠ 0 ∧ (taylor (-1) (g.leading φ n j)).coeff 1 ≠ 0 ∧
    g.leading φ n j = (1+X)*(C ((g.leading φ n j).coeff r)*X^r) :=
  adjacent w.initial w.root w.narrow

theorem strict_loss (hw : Window g e) : 0 < j*e := by
  obtain ⟨r,hr,hi,_⟩ := w.two
  have hl : (m-1)*a+s < n+(j+r)*a+j*e := lt_of_not_ge (fun h => hr (hw.low φ h))
  have hu : n+(j+(r+1))*a ≤ m*a := le_of_not_gt (fun h => hi (grid_high φ g h))
  rw [← add_assoc,Nat.succ_mul] at hu
  have he : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  omega

theorem present : Path.Present g.base k := by
  by_contra hn
  have hh := w.strict_loss (g.missing hn)
  simp at hh

theorem positive : 0 < j := Nat.pos_of_ne_zero fun he => by
  have := w.strict_loss g.window
  simp [he] at this

theorem sharp : ∃ b ∈ g.colors φ, g.pole φ n (m-(j+1)) b ≠ 0 := by
  obtain ⟨r,_,_,hne,_⟩ := w.two
  by_contra! hz
  have hv := w.vanished (show j+1 ≤ m by have := w.upper_index;have := g.three;omega) hz
  apply hne
  have e := congrArg (fun P : K[X] => P.coeff j) hv
  simp only [dilate_entry,coeff_mul_X_pow',Nat.le_succ,ite_true,Nat.add_sub_cancel_left,coeff_zero] at e
  exact e

end Initial

end StanleyM3.Shared
