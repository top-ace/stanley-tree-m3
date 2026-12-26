module
public import StanleyM3.Disjoint.Motion

/-! The sum of squares of oriented areas is a positive quadratic
form invariant under every symmetry of the two centered lists. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
variable {L M N : V →ₗ[ℚ] V}

def bil (A B : Fin m → V) (x y : V) : ℚ :=
  (∑ i, det x (A i) * det y (A i)) + ∑ i, det x (B i) * det y (B i)

theorem bil_symm (A B : Fin m → V) (x y : V) : bil A B x y = bil A B y x := by
  simp only [bil,mul_comm]

theorem bil_add (A B : Fin m → V) (x y z : V) :
    bil A B x (y+z) = bil A B x y + bil A B x z := by
  simp only [bil,add_det,mul_add,sum_add_distrib];ring

theorem bil_scale (A B : Fin m → V) (x y : V) (c : ℚ) :
    bil A B x (c • y) = c * bil A B x y := by
  simp only [bil,scale_det,mul_add,mul_sum]
  simp only [mul_left_comm c]

theorem bil_neg (A B : Fin m → V) (x y : V) :
    bil A B (-x) (-y) = bil A B x y := by simp [bil]

theorem bil_self (A B : Fin m → V) (x y : V) (c : ℚ) :
    bil A B (x+c • y) (x+c • y) = bil A B x x + 2*c*bil A B x y + c^2*bil A B y y := by
  rw [bil_add,bil_scale,bil_symm _ _ _ x,bil_add,bil_scale,
    bil_symm _ _ (x + c • y) y,bil_add,bil_scale,bil_symm _ _ y x]
  ring

theorem bil_nonneg (A B : Fin m → V) (x : V) : 0 ≤ bil A B x x :=
  add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem bil_pos (h : Wide A B) (hx : x ≠ 0) : 0 < bil A B x x := by
  have hh (C : Fin m → V) : 0 ≤ ∑ i, det x (C i) * det x (C i) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have hp (C : Fin m → V) (i : Fin m) (hn : det x (C i) ≠ 0) :
      0 < ∑ j, det x (C j) * det x (C j) :=
    sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hn⟩
  by_contra hn
  exact h x hx 0 (fun i => by_contra fun he => hn (add_pos_of_pos_of_nonneg (hp A i he) (hh B)))
    (fun i => by_contra fun he => hn (add_pos_of_nonneg_of_pos (hh A) (hp B i he)))

theorem wide_norm (g : Config A B D a) : Wide (normed A) (normed B) := by
  intro d hd c hl hr
  apply g.wide d hd (c+det d (center A))
  · intro i
    simpa [normed,sub_eq_iff_eq_add] using hl i
  intro i
  rw [g.centers]
  simpa [normed,sub_eq_iff_eq_add] using hr i

theorem Motion.bil_eq (g : Motion A B L) (x y : V) :
    bil A B (L x) (L y) = bil A B x y := by
  have hh (C : Fin m → V) (hc : Preserves L C) :
      ∑ i, det (L x) (C i) * det (L y) (C i) = ∑ i, det x (C i) * det y (C i) := by
    obtain ⟨p,hp⟩ := hc
    rw [← Equiv.sum_comp p]
    exact sum_congr rfl fun i _ => by rw [← hp,g.area,g.area]
  rw [bil,bil,hh A g.first,hh B g.second]

theorem Motion.pair (g : Motion A B L) (x : V) :
    2*bil A B x (L x) = tr L * bil A B x x := by
  have he := congrArg (bil A B (L x)) (trace_eq g.area x)
  rw [bil_add,bil_scale,g.bil_eq,g.bil_eq,bil_symm _ _ (L x),← two_mul] at he
  exact he


theorem Motion.test (g : Motion A B L) (x : V) (c : ℚ) :
    bil A B (x+c • L x) (x+c • L x) = (1+c*tr L+c^2)*bil A B x x := by
  rw [bil_self,g.bil_eq]
  linear_combination c * (g.pair x)

theorem Motion.range (g : Motion A B L) (h : Wide A B) (hx : x ≠ 0) :
    -2 ≤ tr L ∧ tr L ≤ 2 := by
  have he (c : ℚ) : 0 ≤ 1 + c*tr L + c^2 :=
    nonneg_of_mul_nonneg_left (by rw [← g.test];exact bil_nonneg ..) (bil_pos h hx)
  constructor <;> linarith [he 1, he (-1)]

theorem Motion.vanish (g : Motion A B L) (h : Wide A B) (hc : 1+c*tr L+c^2=0) (x : V) :
    x+c • L x=0 := by
  by_contra hn
  have hp := bil_pos h hn
  rw [g.test,hc,zero_mul] at hp
  exact lt_irrefl _ hp

theorem Motion.half (g : Motion A B L) (h : Wide A B) (ht : tr L = -2) :
    ∀ x, L x = -x := by
  intro x
  have he := g.vanish h (c := 1) (by rw [ht];norm_num) x
  rw [one_smul] at he
  exact eq_neg_of_add_eq_zero_right he

theorem Motion.fixed (g : Motion A B L) (h : Wide A B) (ht : tr L = 2) :
    ∀ x, L x = x := by
  intro x
  have he := g.vanish h (c := -1) (by rw [ht];norm_num) x
  rw [neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he.symm

def HasHalf (A B : Fin m → V) := ∃ L : V →ₗ[ℚ] V, Motion A B L ∧ ∀ x, L x = -x

theorem Motion.odd (g : Motion A B L) (h : Wide A B) (hx : A i ≠ 0)
    (hno : ¬ HasHalf A B) (hneq : L (A i) ≠ A i) : tr L = -1 := by
  obtain ⟨n,hn⟩ := orbit_integer g.first hx g.area
  obtain ⟨hl,hr⟩ := g.range h hx
  have hn' : -2 ≤ n ∧ n ≤ 2 := by rw [← hn] at hl hr; exact_mod_cast And.intro hl hr
  have hd := trace_eq g.area
  rcases (show n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact (hno ⟨L,g,g.half h (by simpa using hn.symm)⟩).elim
  · simpa using hn.symm
  · exfalso
    refine hno ⟨_,g.comp g,fun x => ?_⟩
    have he := hd x
    rw [← hn,Int.cast_zero,zero_smul] at he
    exact eq_neg_of_add_eq_zero_left he
  · exfalso
    refine hno ⟨_,g.comp (g.comp g),fun x => ?_⟩
    have he := hd x
    have he' := hd (L x)
    rw [← hn,Int.cast_one,one_smul] at he he'
    change L (L (L x)) = _
    apply add_right_cancel (b := L x)
    rw [he']
    conv_rhs => rw [← he]
    abel
  exact (hneq (g.fixed h (by simpa using hn.symm) _)).elim

end StanleyM3.Disjoint.Plot
