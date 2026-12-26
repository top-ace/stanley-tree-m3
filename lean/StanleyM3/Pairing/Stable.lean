module
public import StanleyM3.Pairing.FirstLayer

/-! Changes of a marked direction by a positive-order multiple of
another admissible direction leave the first possible layer unchanged. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {D E : Op} {c : ℕ → ℕ} {e : ℕ} {f g : RTree → R}

theorem low_cost_one (hb : 2*L < a) (ha : Low L A) (h0 : layer A 0 = 0) (e : ℕ) :
    CostLow (price a L e) 1 A := by
  apply CostLow.of_partials (agree_zero.mpr fun i hi => by rw [show i=0 by omega,h0])
  intro i hi
  have := price_changed hi
  rw [ha i (by omega)]
  simp [CostLow]

theorem cost_perturb (hd : Direction a L c D) (he : Direction a L c E)
    (ha : Low L A) (hA : CostLow c 1 A) (hf : CostLow c n F) (j : ℕ) :
    CostLow c (n+1) (((D+A • E)^j) F - (D^j) F) := by
  induction j with
  | zero => simp [CostLow]
  | succ j ih =>
    rw [pow_succ',pow_succ' D,mul_apply_eq_comp,mul_apply_eq_comp (f := D),
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,add_sub_right_comm,← map_sub]
    apply (hd.cost ih).add
    rw [Nat.add_comm]
    exact hA.mul (he.cost ((hd.add (he.scale ha)).cost_pow hf _))

theorem panel_factor (p : Pair a m s l h u u) (hd : Direction a L c D)
    (hf : ∀ x ∈ l+h, D x.Q = f x) (i j : ℕ) :
    layer ((D^j) (bigDelta l h)) i = (j.factorial:R) * T i j l h f := by
  rw [pencil_difference p hd hf,layer_smul,nsmul_eq_mul]
  rfl

theorem T_congr (hf : ∀ z ∈ l+h, f z = g z) (n j : ℕ) :
    T n j l h f = T n j l h g := by
  rw [T,T,panel,panel,pencil,pencil,pencil,pencil,
    lin_congr (l := l) (g := Q) (g' := Q) (f := f) (f' := g)
      (fun _ _ => rfl) (fun _ hz => hf _ (Multiset.mem_add.mpr (.inl hz))),
    lin_congr (l := h) (g := Q) (g' := Q) (f := f) (f' := g)
      (fun _ _ => rfl) (fun _ hz => hf _ (Multiset.mem_add.mpr (.inr hz)))]

theorem Stage.stable (w : Stage a m s k L e l h u)
    (hf : Supports a L e (l+h) f) (hg : Supports a L e (l+h) g)
    (ha : Low L A) (h0 : layer A 0 = 0) (j : ℕ) :
    T (m*k) j l h (fun z => f z + A * g z) = T (m*k) j l h f := by
  obtain ⟨D,hD,hf⟩ := hf
  obtain ⟨E,hE,hg⟩ := hg
  have ht : ∀ z ∈ l+h, (D + A • E) z.Q = (fun y => f y+A*g y) z :=
    fun z hz => by rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hf z hz,hg z hz]
  have hh := cost_perturb hD hE ha (low_cost_one w.half ha h0 e)
    (show CostLow _ _ (bigDelta l h) from w.precision) j
  have he := agree_sub.mp (hh.original w.price_le) (m*k) (Nat.lt_succ_self _)
  rw [panel_factor w.toPair (hD.add (hE.scale ha)) ht,panel_factor w.toPair hD hf] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

theorem Stage.common_shift (w : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f)
    (ha : Low L A) (h0 : layer A 0 = 0) (j : ℕ) :
    T (m*k) j l h (fun z => f z + A) = T (m*k) j l h f := by
  simpa only [mul_one] using w.stable hf (w.constant (low_degree (F := 1) (by simp))) ha h0 j

theorem part_pow (i n : ℕ) (F : R) : (part i ^ n) F = pd i n F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,pd_succ,part_apply]

end StanleyM3.Pairing

