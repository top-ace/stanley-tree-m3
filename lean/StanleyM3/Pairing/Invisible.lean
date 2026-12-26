module
public import StanleyM3.Pairing.PaidMark

/-! A triangular change of coordinates can add a sum of admissible
directions multiplied by coefficients of positive weight. Such a
column has no effect on any first-layer comparison. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {t : Multiset RTree} {f g : RTree → R}

inductive Invisible (a L e : ℕ) (t : Multiset RTree) : (RTree → R) → Prop
  | term {f : RTree → R} {A : R} :
      Supports a L e t f → Low L A → layer A 0 = 0 → Invisible a L e t (fun x => A*f x)
  | plus {f g : RTree → R} :
      Invisible a L e t f → Invisible a L e t g → Invisible a L e t (fun x => f x+g x)
  | congr {f g : RTree → R} :
      Invisible a L e t f → (∀ x ∈ t, f x = g x) → Invisible a L e t g

namespace Invisible

theorem supported (h : Invisible a L e t f) : Supports a L e t f := by
  induction h with
  | term hf ha _ => exact hf.scale ha
  | plus _ _ hf hg => exact hf.plus hg
  | congr _ hh hf => exact hf.congr hh

theorem scale (h : Invisible a L e t f) (ha : Low L A) :
    Invisible a L e t (fun z => A*f z) := by
  induction h with
  | term hf hb h₀ =>
    exact (term hf (ha.mul hb) (by rw [layer_mul_zero_index,h₀,mul_zero])).congr
      (fun _ _ => mul_assoc ..)
  | plus _ _ hf hg => exact (hf.plus hg).congr (fun _ _ => (mul_add ..).symm)
  | congr _ hh hf => exact hf.congr (fun _ hx => congrArg (A * ·) (hh _ hx))

theorem common (w : Stage a m s k L e l h u) (ha : Low L A) (h0 : layer A 0 = 0) :
    Invisible a L e (l+h) (fun _ => A) :=
  (term (w.constant (low_degree (F := 1) (by simp))) ha h0).congr (fun _ _ => mul_one _)

theorem adjust (w : Stage a m s k L e l h u) (hf : Invisible a L e (l+h) f)
    (hg : Supports a L e (l+h) g) (n : ℕ) :
    T (m*k) n l h (fun z => g z+f z) = T (m*k) n l h g := by
  induction hf generalizing g with
  | term ht ha h0 => exact w.stable hg ht ha h0 n
  | plus ht _ ih ih' =>
    exact (T_congr (fun _ _ => (add_assoc ..).symm) _ _).trans
      ((ih' (hg.plus ht.supported)).trans (ih hg))
  | congr _ hh ih =>
    exact (T_congr (fun z hz => congrArg (g z + ·) (hh _ hz).symm) _ _).trans (ih hg)

theorem compare (w : Stage a m s k L e l h u) (hf : Invisible a L e (l+h) f)
    (hg : Supports a L e (l+h) g) {p : RTree → R} (hp : ∀ x ∈ l+h, p x = g x+f x)
    (n : ℕ) : T (m*k) n l h p = T (m*k) n l h g :=
  (T_congr hp _ _).trans (hf.adjust w hg n)

end Invisible

def effSlope (a L e : ℕ) (x : RTree) :=
  shift e * slope (a-L) x - (if e = 0 then (1:R) else 0)

/-- One more (possibly paid) mark, with its common prefix removed. -/
structure Probe (a m s k L e : ℕ) (l h u : Multiset RTree)
    (ε : ℚ) (f g : RTree → R) : Prop extends Stage a m s k L e l h u where
  later : k < L
  flag : ∀ z ∈ l+h, bit z k = ε
  support : Supports a L e (l+h) f
  lead : ∀ z ∈ l+h, WeightAt (f z) k (g z)
  change : Invisible a L e (l+h) (fun z => effSlope a L e z - f z)

theorem Here.probe {t : ℕ} (w : Here a m s k j b t l h u) :
    Probe a m s k j (k-t) l h u 1 (scaled (k-t) (newMark j t))
      (scaled (k-t) (upperLayer j t)) := by
  have he := w.small.2
  refine ⟨w.stageJ,w.later,fun z hz => by rw [bit,ite_eq_left (w.here z hz)],
    w.mark_support w.stageJ,fun _ hx => w.j_lead hx,?_⟩
  have hs := (w.old_support _ w.stageJ).plus (w.prefix_support _ w.stageJ)
  have h0 : layer (shift (k-t)) 0 = 0 := layer_pure_zero (shift_pure _) (by omega)
  apply (Invisible.term hs w.stageJ.shift_low h0).congr
  intro y hy
  rw [effSlope,ite_eq_right (by omega),sub_zero,scaled,newMark,slope,
    ← E_eq (w.maximal y hy),E_split _ w.jpos (w.half.trans_eq (w.maximal y hy).symm)]
  ring

end StanleyM3.Pairing

