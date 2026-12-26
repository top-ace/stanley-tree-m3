module
public import StanleyM3.Obstruction.QuadraticLayers

/-! A common descending induction for the two uses of the nesting
identity. A linear condition holds on the means in the auxiliary
cost argument and on the weighted differences in the last-column argument. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open RTree
open StanleyM3.Path (number nested)
variable {g : Candidates}

def Candidates.first (g : Candidates) : Fin g.m := ⟨0,by have := g.three; omega⟩
def Candidates.second (g : Candidates) : Fin g.m := ⟨1,by have := g.three; omega⟩

theorem Candidates.distinct (g : Candidates) : g.b g.first ≠ g.b g.second :=
  g.b_inj.ne (by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this)

abbrev countsAt (v : ℕ) (x : RTree) : ℚ := number x v
abbrev pairAt (v w : ℕ) (x : RTree) : ℚ := Path.quadratic x v w
abbrev nestsAt (v w : ℕ) (x : RTree) : ℚ := nested x v w

structure Rule (g : Candidates) (P : (RTree → ℚ) → Prop) : Prop where
  cong : ∀ {f h}, P f → (∀ x ∈ g.B, f x = h x) → P h
  const : ∀ c, P (fun _ => c)
  last : P (countsAt g.r)
  add : ∀ {f h}, P f → P h → P (fun x => f x + h x)
  sub : ∀ {f h}, P f → P h → P (fun x => f x - h x)
  scale : ∀ c, ∀ {f}, P f → P (fun x => c * f x)
  pair : ∀ v w, g.r ≤ w → w < v → v+w < g.a → P (pairAt v w)

namespace Rule
variable {P : (RTree → ℚ) → Prop} (h : Rule g P) {v w : ℕ}
include h

theorem count (hw : g.r ≤ w) : P (countsAt w) := by
  rcases hw.eq_or_lt with rfl|hw
  · exact h.last
  apply h.cong (h.const (countsAt w (g.x g.first)))
  intro x hx
  exact_mod_cast (g.limits.above w hw _ (g.left g.first) x hx)

theorem product (hw : g.r ≤ w) (hv : w < v) :
    P (fun x => countsAt v x * countsAt w x) := by
  apply h.cong (h.scale (countsAt v (g.x g.first)) (h.count hw))
  intro x hx
  have he : number (g.x g.first) v = number x v := g.limits.above v (hw.trans_lt hv) _ (g.left g.first) x hx
  simp only [countsAt,he]

theorem nests_aux (n : ℕ) (hw : g.r ≤ w) (hv : w < v) (hn : g.a ≤ v+n) :
    P (nestsAt v w) := by
  have hp := g.nk
  have hk := g.kr
  have hh (v w : ℕ) (hw : g.r ≤ w) (hv : w < v) (he : g.a ≤ v+w) : P (nestsAt v w) := by
    refine h.cong (h.product hw hv) fun x hx => ?_
    rw [nestsAt,Path.forced_nesting (by omega) hv (by rw [g.cmp.maximal _ hx]; exact he),
      Nat.cast_mul]
  induction n generalizing v w with
  | zero => exact hh v w hw hv (by omega)
  | succ n ih =>
    by_cases he : g.a ≤ v+w
    · exact hh v w hw hv he
    have h₁ := h.product hw hv
    have h₂ := ih (v := v+w) (w := v) (by omega) (by omega) (by omega)
    have h₃ := ih (v := v+w) (w := w) hw (by omega) (by omega)
    refine h.cong (h.sub (h.add (h.add h₁ h₂) h₃) (h.pair v w hw hv (by omega))) ?_
    intro x hx
    rw [pairAt,Path.nest (by omega) hv (by rw [g.cmp.maximal _ hx]; omega)]
    unfold countsAt nestsAt
    ring

theorem diagonal : P (fun x => 2*pairAt g.r g.r x - countsAt g.r x ^ 2) := by
  have hp := g.nk
  have hk := g.kr
  have hh := h.nests_aux g.a (v := 2*g.r) (w := g.r) le_rfl (by omega) (by omega)
  refine h.cong (h.sub (h.scale 2 hh) h.last) ?_
  intro x hx
  rw [pairAt,Path.nest_diagonal (by omega) (by rw [g.cmp.maximal _ hx]; exact g.half),
    Nat.cast_choose_two]
  unfold countsAt nestsAt
  ring

end Rule
end StanleyM3.Obstruction
