module
public import StanleyM3.Obstruction.Projection
public import StanleyM3.Obstruction.FromComparison

/-! Bounds in the total degree of the free marks. Each factor Q has at
most one of them because 2(a−k) > a. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
variable {w : Window} {f g : R} {m n : ℕ} {ν : Exp} {l h : Multiset RTree}

def MarkBound (w : Window) (m : ℕ) (f : R) : Prop :=
  ∀ ν : Exp, f.coeff ν ≠ 0 → ν w.a + ν (w.a-w.k) ≤ m

theorem MarkBound.sub (hf : MarkBound w m f) (hg : MarkBound w m g) :
    MarkBound w m (f-g) := by
  intro ν hn
  by_contra hh
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    not_ne_iff.mp (mt (hf ν) hh),not_ne_iff.mp (mt (hg ν) hh),sub_self] at hn
  exact hn rfl

theorem MarkBound.mul (hf : MarkBound w m f) (hg : MarkBound w n g) :
    MarkBound w (m+n) (f*g) := by
  intro ν hn
  rw [MvPolynomial.coeff_mul] at hn
  obtain ⟨⟨μ,κ⟩,hmem,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : μ+κ = ν := mem_antidiagonal.mp hmem
  have hm := hf μ (left_ne_zero_of_mul hne)
  have hn := hg κ (right_ne_zero_of_mul hne)
  rw [← he,Finsupp.add_apply,Finsupp.add_apply]
  omega

theorem MarkBound.part (hf : MarkBound w m f) (d : ℕ → ℕ) (t : ℕ) :
    MarkBound w m (M3.part d t f) := by
  intro ν hn
  apply hf
  intro h
  rw [part_coeff,h] at hn
  simp at hn

theorem orig_mark_min (w : Window) (ν : Exp) :
    (w.a-w.k) * (ν w.a + ν (w.a-w.k)) ≤ orig ν := by
  obtain ⟨μ,hμ,hm⟩ := tag_decompose w.diff ν
  conv_rhs => rw [hm,tag,map_add,map_add,orig_single,orig_single]
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right (ν w.a) (Nat.sub_le w.a w.k)
  omega

theorem markBound_single (hf : (wt f).natDegree ≤ w.a) : MarkBound w 1 f := by
  intro ν hn
  have he := (orig_mark_min w ν).trans (coeff_weight_le hf hn)
  by_contra! hh
  have ht : (w.a-w.k)*2 ≤ w.a := (Nat.mul_le_mul_left _ hh).trans he
  have := w.half
  omega

theorem markBound_forest (hl : ∀ x ∈ l, x.order = w.a) :
    MarkBound w l.card (forest l) := by
  induction l using Multiset.induction_on with
  | empty =>
    intro ν hn
    simp [MvPolynomial.coeff_one] at hn
    subst ν
    simp
  | cons x l ih =>
    rw [forest_cons,Multiset.card_cons,Nat.add_comm]
    apply MarkBound.mul
    · exact markBound_single ((bounds x).1.trans_eq (hl x (by simp)))
    exact ih fun y hy => hl y (Multiset.mem_cons_of_mem hy)

theorem forest_weight (hl : ∀ x ∈ l, x.order = w.a) (hm : l.card = m) :
    (wt (forest l)).natDegree ≤ w.a*m := by
  have h := (forest_bound l).1
  rwa [M3.total_equal hl,hm,Nat.mul_comm] at h

theorem core_bounds (hl : ∀ x ∈ l, x.order = w.a) (hh : ∀ x ∈ h, x.order = w.a)
    (hm : l.card = w.n+3) (hm' : h.card = w.n+3) (d : ℕ → ℕ) (t : ℕ) :
    MarkBound w (w.n+3) (M3.part d t (M3.core l h)) ∧
      (wt (M3.part d t (M3.core l h))).natDegree ≤ w.a*(w.n+3) := by
  have h₁ := markBound_forest hl
  have h₂ := markBound_forest hh
  rw [hm] at h₁
  rw [hm'] at h₂
  refine ⟨(h₁.sub h₂).part _ _,M3.part_upper _ _ ?_⟩
  rw [M3.core,map_sub]
  exact (natDegree_sub_le _ _).trans (max_le (forest_weight hl hm) (forest_weight hh hm'))

theorem MarkBound.tag (hf : MarkBound w m f) (hν : clean w ν) {i j : ℕ}
    (he : f.coeff (tag w.a (w.a-w.k) ν i j) ≠ 0) : i+j ≤ m := by
  have h := hf _ he
  rwa [tag_a w.diff hν,tag_z w.diff hν] at h

theorem MarkBound.below (hf : MarkBound w m f) (hν : clean w ν) {d i : ℕ}
    (hd : m < d) (hi : i ≤ d) : pick w ν f d i = 0 := by
  by_contra he
  exact hd.not_ge ((Nat.sub_add_cancel hi).symm.le.trans (hf.tag hν he))

theorem MarkBound.pderiv (hf : MarkBound w (m+1) f) :
    MarkBound w m (MvPolynomial.pderiv w.a f) := by
  intro ν hn
  rw [MvPolynomial.coeff_pderiv] at hn
  have h := hf _ (left_ne_zero_of_mul hn)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne w.diff.symm] at h
  omega

end StanleyM3.Obstruction
