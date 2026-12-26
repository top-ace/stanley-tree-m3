module
public import StanleyM3.Gamma.PressureRoot

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m}

theorem root_gradient (p : Matching g x y) (f : RTree → R) {D : R}
    (hd : ∀ z ∈ l+h, slope (a-k) z = D+label k z) :
    markOne l h (fun z => -slope (a-k) z) (fun z => shift e * f z) =
      (shift e * (-1:R)^(m-1)) * (-(projection k x y f).eval D) := by
  rw [projection_eval p,neg_neg,markOne_sum p,markOne_sum p,Finset.mul_sum]
  have he (u : Fin m → RTree) (hu : ∀ i, u i ∈ l+h) (i : Fin m) :
      (∏ j ∈ univ.erase i, -slope (a-k) (u j)) =
        (-1:R)^(m-1) * ∏ j ∈ univ.erase i, (label k (u j)+D) := by
    rw [prod_congr rfl (g:=fun j => (-1:R)*(label k (u j)+D))
      (fun j _ => by rw [hd _ (hu j),neg_one_mul,add_comm]),
      prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  rw [he _ p.inL,he _ p.inR]
  ring

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem fixed (v : ℚ) : T w m l h (marker a k j e v) =
    -T w (m-1) l h (fun z => -slope (a-k) z) := by
  have ht := H.response_zero v
  rw [value_two g H.small (H.marked v),H.wiggle] at ht
  exact eq_neg_of_add_eq_zero_right ht

theorem top_vanish :
    layer (markOne l h (fun z => -slope (a-k) z) (StanleyM3.Gamma.paidMark a j e)) w=0 := by
  let F := linProd (fun z => -slope (a-k) z) (StanleyM3.Gamma.paidMark a j e) l -
      linProd (fun z => -slope (a-k) z) (StanleyM3.Gamma.paidMark a j e) h
  have he : Pairing.focus w F = C (-T w (m-1) l h (fun z => -slope (a-k) z)) := by
    apply scalar_ext
    intro v
    rw [focus_eval _ _ (pure_scalar v),eval_C,← H.fixed v,T,panel_top g.toPair]
    unfold F
    rw [eval_sub,Pairing.lin_eval,Pairing.lin_eval]
    rfl
  change layer (F.coeff 1) w=0
  rw [← focus_coeff,he,coeff_C,ite_eq_right (by decide)]

theorem impossible : False := by
  obtain ⟨D,hd⟩ := g.common_slope
  have hh := H.top_vanish
  have hc := project_constant (f:=slope (a-j)) (x:=x) (y:=y) (k:=k) (fun _ => H.junction)
  have he : (projection k x y (slope (a-j))).eval D =
      (projection k x y (slope (a-j))).eval (-label k (x t)) := by rw [hc,eval_C,eval_C]
  unfold StanleyM3.Gamma.paidMark at hh
  rw [root_gradient H.toMatching (slope (a-j)) hd,he,project_at] at hh
  have h₀ : Starts 0 ((-1:R)^(m-1)) := by
    rw [starts_zero,layer_pow_zero_index]
    exact pow_ne_zero _ (by simp [layer])
  have h₂ : Starts e (shift e) :=
    ⟨(weight_pure (shift_pure e)).low,by rw [layer_pure_eq (shift_pure e)];exact shift_ne _⟩
  have h₃ : Starts ((m-1)*k) (discr x k t) := by
    have ht := finite_weight (T:=univ.erase t)
      (F:=fun i => label k (x i)-label k (x t)) (A:=fun i => label k (x i)-label k (x t))
      (k:=k) (fun i _ => (weight_pure (show Pure k (label k (x i)) from layer_pure ..)).sub
        (weight_pure (show Pure k (label k (x t)) from layer_pure ..)))
    rw [card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin] at ht
    exact ⟨ht.low,ht.value.trans_ne (discr_ne H.toMatching t)⟩
  have hv := (h₂.mul h₀).mul (H.delta.mul h₃).neg
  rw [show e+0+(μ+(m-1)*k)=w by have := H.charge;have := H.order;omega] at hv
  exact hv.2 hh

end Mismatch

theorem Gate.paired (p : Gate g x y q w b j) (t : Fin m) :
    Path.code (y t) j = Path.code (x t) j := by
  by_contra hn
  obtain ⟨_,_,H⟩ := p.mismatch t hn
  exact H.impossible

end StanleyM3.Gamma
