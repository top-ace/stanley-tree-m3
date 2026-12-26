module
public import StanleyM3.Gamma.Kernel

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m} {f f' : RTree → R}

theorem project_value (p : Matching g x y) (hD : ∀ i, price a L e i ≤ i)
    (hcost : CostLow (price a L e) w (bigDelta l h))
    (hs : Supports a L e (l+h) (label k))
    (hc : Supports a L e (l+h) (fun _ => 1)) (i : ℕ) :
    Agree w (contraction x y (weights k x i) Q) 0 := by
  apply project_agree p
  intro z
  have hf := (hs.plus (hc.scale (low_const L z))).congr (g:=fun x => label k x+scalar z)
    (fun x _ => by simp)
  have he := panel_precision g hD hcost hf (m-1)
  simp only [panel,Pairing.pencil] at he
  rw [markOne,← lin_reverse Q,← lin_reverse Q,coeff_sub,coeff_reflect,coeff_reflect,
    g.lenL,g.lenR,revAt_le (show 1≤m by have := g.three;omega)]
  exact he

theorem project_direction (p : Matching g x y) (hD : ∀ i, price a L e i ≤ i)
    (hv : CostLow (price a L e) w (bigDelta l h))
    (hs : Supports a L e (l+h) (label k)) (hc : Supports a L e (l+h) (fun _ => 1))
    (hf : Supports a L e (l+h) f) (i : ℕ) :
    Agree w (contraction x y (weights k x i) f) 0 := by
  apply project_agree p
  intro z
  have ht := (hs.plus (hc.scale (low_const L z))).congr (g:=fun x => label k x+scalar z)
    (fun x _ => by simp)
  rw [markOne,coeff_sub,agree_sub]
  apply agree_coeff
  intro v
  rw [lin_eval,lin_eval,← agree_sub]
  have he := panel_precision g hD hv (ht.plus (hf.scale (low_const L v))) m
  rwa [panel_top g.toPair] at he

def paidMark (a j e : ℕ) (z : RTree) := shift e * slope (a-j) z

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem constant (ha : Low j A) : Supports a j e (l+h) (fun _ => A) := by
  have hv : Direction a j (price a j e) (Pairing.part a) := by
    simpa using H.direction H.positive
  exact ⟨_,hv.scale ha,fun _ hx => by rw [LinearMap.smul_apply,smul_eq_mul,part_apply,
    top_deriv (g.maximal _ hx),mul_one]⟩

theorem old : Supports a j e (l+h) (slope (a-k)) :=
  ⟨_,H.direction H.past,fun _ _ => rfl⟩

theorem support : Supports a j e (l+h) (StanleyM3.Gamma.paidMark a j e) :=
  ⟨_,H.raised,fun _ _ => rfl⟩

theorem theta : Supports a j e (l+h) (label k) := by
  let A := slope (a-k) g.base-label k g.base
  have ht := H.past
  have ha : Low j A := (Shared.low_slope (g.left _ g.mem) ht.le).sub (low_layer _ ht.le)
  apply (H.old.minus (H.constant ha)).congr
  intro z hz
  have he := slope_difference g.toPair g.failure g.common (show g.base ∈ l+h by simp [g.mem]) hz
  unfold A
  linear_combination he

theorem lower (i : ℕ) :
    Agree w (contraction x y (weights k x i) (StanleyM3.Gamma.paidMark a j e)) 0 :=
  project_direction H.toMatching H.affordable H.precision H.theta
    (H.constant (Pairing.low_degree (by simp))) H.support i

end Mismatch

end StanleyM3.Gamma
