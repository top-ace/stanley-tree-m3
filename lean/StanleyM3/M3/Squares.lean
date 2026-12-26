module
public import StanleyM3.M3.MarkPrecision
public import Mathlib.Algebra.MvPolynomial.Funext
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem leading_product (h : Agree n F 0) (g : Agree m G 0) :
    layer (F*G) (n+m) = layer F n * layer G m := by
  rw [layer,map_mul,coeff_mul,Finset.sum_eq_single_of_mem (n,m) (by simp)]
  · rfl
  rintro ⟨i,j⟩ hi he
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hi he
  by_cases hn : i < n
  · rw [show (wt F).coeff i = 0 from layers_agree h hn,zero_mul]
  rw [show (wt G).coeff j = 0 from layers_agree g (by omega),mul_zero]

inductive Squares : R → Prop
  | term (A : R) : Squares (A^2)
  | add {F G : R} : Squares F → Squares G → Squares (F+G)

theorem Squares.mul (h : Squares F) (A : R) : Squares (F*A^2) := by
  induction h with
  | term B => rw [← mul_pow];exact .term _
  | add _ _ hf hg => rw [add_mul];exact .add hf hg

def PositiveLead (F : R) := ∀ i, Agree i F 0 → ∀ φ : ℕ → ℚ, 0 ≤ MvPolynomial.eval φ (layer F i)

theorem PositiveLead.split (hf : PositiveLead F) (hg : PositiveLead G)
    (h : Agree i (F+G) 0) : Agree i F 0 ∧ Agree i G 0 := by
  induction i with
  | zero => exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (h.mono (Nat.le_succ i))
    have he := layers_agree h (show i < i+1 by omega)
    rw [Connected.layer_add] at he
    have ea : layer F i = 0 := by
      apply MvPolynomial.funext
      intro φ
      have hφ := congrArg (MvPolynomial.eval φ) he
      rw [map_add,map_zero] at hφ
      rw [map_zero]
      exact le_antisymm ((le_add_of_nonneg_right (hg i hb φ)).trans_eq hφ) (hf i ha φ)
    rw [ea,zero_add] at he
    constructor
    · refine agree_zero.mpr fun j hj => ?_
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|lt
      · exact ea
      exact layers_agree ha lt
    refine agree_zero.mpr fun j hj => ?_
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|lt
    · exact he
    exact layers_agree hb lt

theorem Squares.lead (h : Squares F) : PositiveLead F := by
  induction h with
  | term A =>
    intro i hi φ
    rw [sq] at hi ⊢
    by_cases e : A = 0
    · simp [e,layer]
    have hA := starts e
    have hs := hA.mul hA
    have hl := hi.le_first hs.ne
    rw [hs.first_eq] at hl
    rcases hl.eq_or_lt with rfl|lt
    · rw [leading_product hA.1 hA.1,map_mul];exact mul_self_nonneg _
    rw [layers_agree hs.1 lt,map_zero]
  | add _ _ hf hg =>
    intro i hi φ
    obtain ⟨ha,hb⟩ := hf.split hg hi
    rw [Connected.layer_add,map_add]
    exact add_nonneg (hf i ha φ) (hg i hb φ)

theorem Squares.left (hf : Squares F) (hg : Squares G) (h : Agree i (F+G) 0) :
    Agree i F 0 := (hf.lead.split hg.lead h).1

theorem cancel_power (h : Agree (2*n) (F^2) 0) : Agree n F 0 := by
  by_cases he : F = 0
  · subst F;exact Agree.refl _ _
  have hh := (starts he).pow 2
  have e := h.le_first hh.ne
  rw [hh.first_eq] at e
  exact (starts he).1.mono (by omega)

open MvPolynomial (pderiv)

theorem curvature {ι : Type} {s : Multiset ι} {f : ι → R}
    (h : ∀ i ∈ s, pderiv r (pderiv r (f i)) = 0) :
    Squares (L2 r r (s.map f).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,L2_linear (by simp),← sq]
    exact .term _
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,L2_mul,L2_linear (h _ (by simp)),← sq]
    exact .add ((Squares.term _).mul _) ((ih fun j hj => h j (by simp [hj])).mul _)

theorem regular_factor (hs : Starts m F) (hg : Starts n G)
    (hF : pderiv r (pderiv r F) = 0) (hG : Squares (L2 r r G))
    (h : Flat r (m+n) (F*G)) : Agree m (pderiv r F) 0 := by
  have h₁ : Agree (m+n) (pderiv r (F*G)) 0 := h 1 (by decide)
  have h₂ : Agree (m+n) (pderiv r (pderiv r (F*G))) 0 := h 2 le_rfl
  have hh : Agree (2*(m+n)) (L2 r r (F*G)) 0 := by
    rw [L2,sub_eq_add_neg,two_mul]
    exact (h₁.vanish_mul h₁).vanish_add (((hs.mul hg).1.vanish_mul h₂).vanish_neg)
  rw [L2_mul,L2_linear hF,← sq] at hh
  have hz := ((Squares.term _).mul _).left (hG.mul _) hh
  rw [← mul_pow] at hz
  have hv := cancel_power hz
  by_cases he : pderiv r F = 0
  · rw [he];exact Agree.refl _ _
  have hi := (starts he).mul hg
  have e := hv.le_first hi.ne
  rw [hi.first_eq] at e
  exact (starts he).1.mono (by omega)

end StanleyM3.M3
