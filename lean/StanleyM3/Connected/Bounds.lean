module
public import StanleyM3.Connected.Test
public import StanleyM3.Connected.High

/-! Both degree bounds in the connected-set test, and the resulting strict
bound for the total order of a common smaller forest. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
open MvPolynomial (pderiv)
variable {s t l h : Multiset RTree} {a c r j : ℕ}

theorem mark_small {x : RTree} (hx : x.order < j+1) : mark (j+1) x.D = 0 := by
  apply mul_left_cancel₀ (X_ne_zero : (X:ℚ[X]) ≠ 0)
  rw [contribution,pderiv_U,ite_eq_right (not_le_of_gt hx),map_zero,
    coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; exact hx),mul_zero,add_zero,mul_zero]

theorem marks_small (hl : ∀ x ∈ l, x.order < j+1) : marks (j+1) l = 0 := by
  induction l using Multiset.induction_on with
  | empty => simp [marks]
  | @cons x l ih =>
    rw [show marks (j+1) (x ::ₘ l) = mark (j+1) x.D + marks (j+1) l by simp [marks],
      mark_small (hl x (Multiset.mem_cons_self ..)),
      ih (fun y hy => hl y (Multiset.mem_cons_of_mem hy)),zero_add]

theorem marks_large (hc : ∀ x ∈ s, ∀ y ∈ x.children, y.order < j+1) :
    marks (j+1) s = geo (pderiv (j+1) (s.map U).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp [marks]
  | @cons x s ih =>
    have h := hc x (Multiset.mem_cons_self ..)
    rw [show marks (j+1) (x ::ₘ s) = mark (j+1) x.D + marks (j+1) s by simp [marks],
      ih (fun y hy => hc y (Multiset.mem_cons_of_mem hy)),Multiset.map_cons,Multiset.sum_cons,
      map_add (pderiv _),map_add geo,mark_D,geo_derivative,marks_small h,mul_zero]

theorem degree_lt_of_marks (hne : node (s+l) ≠ node (t+h))
    (hU : (node (s+l)).U = (node (t+h)).U)
    (hl : ∀ x ∈ l+h, x.order ≤ r)
    (hm : ∀ j, r < j+1 → marks (j+1) s = marks (j+1) t) :
    (K s t l h).natDegree < r := by
  have hb : (S (node (s+l)) - S (node (t+h))).natDegree ≤ r := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|j) hj
    · omega
    rw [coeff_sub,sub_eq_zero]
    apply S_coeff_eq_of_marks hU
    rw [marks_add,marks_add,hm j hj,marks_small (l := l)
      (fun x hx => (hl x (Multiset.mem_add.mpr (.inl hx))).trans_lt hj),
      marks_small (l := h) (fun x hx => (hl x (Multiset.mem_add.mpr (.inr hx))).trans_lt hj)]
  rw [S_sub,natDegree_X_mul (K_ne hne)] at hb
  exact hb

/-- General connected-set degree bound. The only information from the
weight window needed here is its weight-a layer. -/
theorem degree_lt (ha : ∀ x ∈ s+t, x.order = a)
    (hc : ∀ x ∈ s+t, ∀ y ∈ x.children, y.order ≤ c)
    (hl : ∀ x ∈ l+h, x.order ≤ c)
    (hU : (node (s+l)).U = (node (t+h)).U)
    (hw : layer (node (s+l)).P a = layer (node (t+h)).P a)
    (hne : node (s+l) ≠ node (t+h)) :
    (K s t l h).natDegree < c := by
  apply degree_lt_of_marks hne hU hl
  intro j hj
  have hbig : ∀ x ∈ s+t, ∀ y ∈ x.children, y.order < j+1 :=
    fun x hx y hy => (hc x hx y hy).trans_lt hj
  have e := high_sum_U ha hbig (fun x hx => (hl x hx).trans_lt hj) hw
  rw [marks_large (s := s) (fun x hx => hbig x (Multiset.mem_add.mpr (.inl hx))),
    marks_large (s := t) (fun x hx => hbig x (Multiset.mem_add.mpr (.inr hx))),e]

theorem marks_common (hcard : s.card = t.card)
    (hm : ∀ x ∈ s+t, ∀ y ∈ s+t, mark j x.D = mark j y.D) :
    marks j s = marks j t := by
  by_cases hz : s+t = 0
  · simp at hz
    rw [hz.1,hz.2]
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hz
  unfold marks
  rw [show (s.map fun x => mark j x.D) = s.map (fun _ => mark j w.D) from
    Multiset.map_congr rfl fun x hx => hm x (Multiset.mem_add.mpr (.inl hx)) w hw,
    show (t.map fun x => mark j x.D) = t.map (fun _ => mark j w.D) from
    Multiset.map_congr rfl fun x hx => hm x (Multiset.mem_add.mpr (.inr hx)) w hw,
    Multiset.map_const',Multiset.map_const',hcard]

/-- Prepared data give the sharper bound even if some children of the
largest branches have order greater than r. -/
theorem degree_lt_prepared (ha : ∀ x ∈ s+t, x.order = a) (hcard : s.card = t.card)
    (hl : ∀ x ∈ l+h, x.order ≤ r)
    (hP : ∀ i < a-r, ∀ x ∈ s+t, ∀ y ∈ s+t, layer x.P i = layer y.P i)
    (hE : ∀ i < a-r, ∀ x ∈ s+t, ∀ y ∈ s+t, pderiv (a-i) x.Q = pderiv (a-i) y.Q)
    (hU : (node (s+l)).U = (node (t+h)).U)
    (hne : node (s+l) ≠ node (t+h)) :
    (K s t l h).natDegree < r := by
  apply degree_lt_of_marks hne hU hl
  intro j hj
  apply marks_common hcard
  intro x hx y hy
  have hxo := ha x hx
  have hyo := ha y hy
  by_cases hv : j+1 ≤ a
  · have hi : a-(j+1) < a-r := by omega
    have he := hE _ hi x hx y hy
    rw [Nat.sub_sub_self hv] at he
    apply mul_left_cancel₀ (X_ne_zero : (X:ℚ[X]) ≠ 0)
    rw [contribution,contribution,pderiv_U,pderiv_U,S_coeff x (by omega),S_coeff y (by omega),
      hxo,hyo,he,hP _ hi x hx y hy]
  rw [mark_small (x := x) (by omega),mark_small (x := y) (by omega)]

theorem branchProduct_add (u v : Multiset RTree) :
    branchProduct (u+v) = branchProduct u * branchProduct v := by
  simp [branchProduct]

/-- A common smaller forest supplies a nonzero factor of K. -/
theorem common_total_lt (hH : forest l = forest h) (hne : node (s+l) ≠ node (t+h))
    (hd : (K s t l h).natDegree < c) : total l < c := by
  have he := forest_injective hH
  subst h
  have hn := K_ne hne
  have hk : K s t l l = (branchProduct s - branchProduct t) * branchProduct l := by
    rw [K,branchProduct_add,branchProduct_add,sub_mul]
  rw [hk] at hn hd
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    branchProduct_degree] at hd
  exact lt_of_le_of_lt (Nat.le_add_left _ _) hd

end StanleyM3.Connected

