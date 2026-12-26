module
public import StanleyM3.Pairing.Coefficients

/-! The pencil retains the entire free-cost prefix. At weight mk only
the two highest powers, m-1 and m, can contribute. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {c : ℕ → ℕ} {D : Op} {f g : RTree → R}

def bigDelta (l h : Multiset RTree) := forest l-forest h

def panel (l h : Multiset RTree) (f : RTree → R) (j : ℕ) :=
  (pencil f l-pencil f h).coeff j

def T (n j : ℕ) (l h : Multiset RTree) (f : RTree → R) := layer (panel l h f j) n

theorem Direction.cost_pow (hd : Direction a L c D) (hf : CostLow c n F) (j : ℕ) :
    CostLow c n ((D^j) F) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',mul_apply_eq_comp]; exact hd.cost ih

theorem Direction.original_pow (hd : Direction a L c D) (hf : Agree (j*a+n) F 0) :
    Agree n ((D^j) F) 0 := by
  induction j generalizing n with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    apply hd.original
    rw [Nat.succ_mul,add_assoc] at hf
    exact ih hf

theorem pencil_difference (p : Pair a m s l h u u) (hd : Direction a L c D)
    (hf : ∀ x ∈ l+h, D x.Q = f x) (j : ℕ) :
    (D^j) (bigDelta l h) = j.factorial • panel l h f j := by
  rw [bigDelta,map_sub,pencil_coeff hd p.left
    (f := f) (fun x hx => hf x (Multiset.mem_add.mpr (.inl hx))),
    pencil_coeff hd p.right (f := f) (fun x hx => hf x (Multiset.mem_add.mpr (.inr hx))),
    panel,coeff_sub,smul_sub]

theorem remove_factorial (hn : Agree n (j.factorial • F) 0) : Agree n F 0 := by
  apply Agree.cancel_smul (Nat.factorial_ne_zero j)
  rwa [smul_zero]

theorem panel_top (p : Pair a m s l h u u) (f : RTree → R) :
    panel l h f m = product f l - product f h := by
  rw [panel,coeff_sub,pencil,pencil,← p.lenL,lin_top,p.lenL,← p.lenR,lin_top]

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem low (hf : Supports a L e (l+h) f) (j : ℕ) :
    Agree (m*k) (panel l h f j) 0 := by
  obtain ⟨D,hd,hf⟩ := hf
  have hh := (hd.cost_pow w.precision j).original w.price_le
  rw [← bigDelta,pencil_difference w.toPair hd hf] at hh
  exact remove_factorial hh

theorem weight_low (hf : Supports a L e (l+h) f) (hi : j*a+i ≤ (m-1)*a+s) :
    layer (panel l h f j) i = 0 := by
  obtain ⟨D,hd,hf⟩ := hf
  have hh : Agree (j*a+(i+1)) (bigDelta l h) 0 :=
    (agree_sub.mpr w.original).mono (by omega)
  have hh' := hd.original_pow hh
  rw [pencil_difference w.toPair hd hf] at hh'
  exact layers_agree (remove_factorial hh') (Nat.lt_succ_self _)

theorem lower_zero (hf : Supports a L e (l+h) f) (hj : j < m-1) :
    T (m*k) j l h f = 0 := by
  have hm := Nat.mul_le_mul_right a hj
  rw [Nat.succ_mul] at hm
  exact w.weight_low hf (by have := w.narrow; omega)

theorem prod_agree (hf : Supports a L e (l+h) f) :
    Agree (m*k) (product f l) (product f h) := by
  have h := w.low hf m
  rwa [panel_top w.toPair,agree_sub] at h

theorem sel_agree (hf : Supports a L e (l+h) f) (j : ℕ) :
    Agree (m*k) (sel f l j) (sel f h j) := by
  have h1 := w.constant (low_degree (F := 1) (by simp))
  have h := agree_coeff (P := linProd (fun _ => 1) f l)
    (Q := linProd (fun _ => 1) f h) (n := m*k) (fun z => by
      rw [lin_eval,lin_eval]
      exact w.prod_agree (h1.plus (hf.scale (low_const _ z)))) j
  simpa only [linProd,map_one,sel] using h

theorem mixed_agree (hg : Supports a L e (l+h) g) (hf : Supports a L e (l+h) f)
    (j : ℕ) : Agree (m*k) ((linProd g f l).coeff j) ((linProd g f h).coeff j) := by
  apply agree_coeff
  intro z
  rw [lin_eval,lin_eval]
  exact w.prod_agree (hg.plus (hf.scale (low_const _ z)))

end Stage
end StanleyM3.Pairing

