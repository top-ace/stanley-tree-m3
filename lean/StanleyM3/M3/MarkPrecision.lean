module
public import StanleyM3.M3.SymmetricMarks

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)

theorem subst_deriv (hr : r ≠ a) (F : R) :
    pderiv r (subst a 0 F) = subst a 0 (pderiv r F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add F G h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X F i h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,map_add,map_mul,map_mul]
    by_cases e : i = a
    · subst i; rw [subst_at,map_zero,pderiv_X_of_ne hr.symm,map_zero]
    rw [subst_ne _ e]
    by_cases e' : i = r
    · subst i;rw [pderiv_X_self,map_one]
    rw [pderiv_X_of_ne e',map_zero]

theorem subst_pd (hr : r ≠ a) (F : R) (t : ℕ) :
    pd r t (subst a 0 F) = subst a 0 (pd r t F) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pd_succ,ih,subst_deriv hr,pd_succ]

theorem subst_layer (F : R) (a i : ℕ) :
    layer (subst a 0 F) i = subst a 0 (layer F i) := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C c => cases i <;> simp [layer,subst,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g => rw [map_add,Connected.layer_add,h,g,Connected.layer_add,map_add]
  | mul_X F j h =>
    rw [map_mul,layer_mul_p]
    by_cases e : j = a
    · subst j; rw [subst_at,mul_zero]
      split <;> simp [layer]
    rw [subst_ne _ e,layer_mul_p,h]
    split <;> simp [subst_ne _ e]

theorem Agree.drop_mark (h : Agree n F G) (a : ℕ) :
    Agree n (subst a 0 F) (subst a 0 G) := by
  intro i hi; rw [subst_layer,subst_layer,h i hi]

theorem mix_mark (hr : r < a) (t j : ℕ) (F : R) :
    subst a 0 (mix a r j t F) = j.factorial • pd r t ((mark a F).coeff j) := by
  have h : subst a 0 (pd a j F) = j.factorial • (mark a F).coeff j := by
    rw [← mark_eval,mark_pd,← coeff_zero_eq_eval_zero,coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  rw [mix,← subst_pd hr.ne,h,pd_smul]

variable {t : ℕ}
theorem Pair.mark_prec (q : Pair a m s l h u v) (hr : r < a) (hc : Clear r u v)
    (hh : a < 2*r) (he : u ≠ v) (heq : sel (slope r) l t = sel (slope r) h t) (j : ℕ) :
    Agree (gap l h u v) (pd r t (col a l h u v j)) 0 := by
  have hv : Agree (gap l h u v) (mix a r j t (delta l h u v)) 0 := by
    rcases lt_trichotomy (j+t) m with h|h|h
    · apply agree_zero.mpr
      intro i hi
      have h₁ := Nat.mul_le_mul_right a (show j+t ≤ m-1 by omega)
      rw [Nat.add_mul] at h₁
      have h₂ := Nat.mul_le_mul_left t hr.le
      have h₃ := (q.gap_small he).1
      exact q.mix_low (by omega)
    · exact q.mixed_gap hr.le hc hh h he heq
    rw [q.mixed_over hr.le hc hh h]
    exact Agree.refl _ _
  have h := hv.drop_mark a
  rw [mix_mark hr,map_zero,← smul_zero j.factorial] at h
  exact h.cancel_smul (Nat.factorial_ne_zero j)


def Flat (r n : ℕ) (F : R) := ∀ t ≤ 2, Agree n (pd r t F) 0

theorem Flat.mul (h : Flat r n F) (G : R) : Flat r n (F*G) := by
  have h₀ := h 0 (by decide)
  have h₁ : Agree n (pderiv r F) 0 := h 1 (by decide)
  have h₂ : Agree n (pderiv r (pderiv r F)) 0 := h 2 le_rfl
  intro t ht
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
  · exact h₀.vanish_left _
  · change Agree n (pderiv r (F*G)) 0
    rw [pderiv_mul]
    exact (h₁.vanish_left _).vanish_add (h₀.vanish_left _)
  change Agree n (pderiv r (pderiv r (F*G))) 0
  rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul]
  exact ((h₂.vanish_left _).vanish_add (h₁.vanish_left _)).vanish_add
    ((h₁.vanish_left _).vanish_add (h₀.vanish_left _))

theorem Flat.add (h : Flat r n F) (g : Flat r n G) : Flat r n (F+G) := by
  intro t ht;rw [pd_add];exact (h t ht).vanish_add (g t ht)

theorem Flat.eval {f : R[X]} (h : ∀ i, Flat r n (f.coeff i)) (G : R) :
    Flat r n (f.eval G) := by
  rw [eval_eq_sum_range]
  induction f.natDegree+1 with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    intro t _; rw [pd_zero_poly]; exact Agree.refl _ _
  | succ k ih =>
    rw [Finset.sum_range_succ]; exact ih.add ((h k).mul _)

theorem Flat.cancel (h : Flat r n (F*G)) (hz : pderiv r G = 0) (hg : Starts 0 G) :
    Flat r n F := by
  intro t ht
  have e := h t ht
  rw [mul_comm,pd_const_mul hz,mul_comm] at e
  exact Agree.cancel (H:=G) (by rw [zero_mul];exact e) hg

theorem Prepared.regular_product (q : Pair a m s l h u v)
    (hp : Prepared a r l h u v) (hr : r < a) (hc : Clear r u v)
    (he : u ≠ v) (hs : r ≤ s ∨ 4 ≤ m) (hx : x ∈ l) :
    Flat r (gap l h u v) (h.map fun y => tailQ y-tailQ x).prod := by
  have hh := (q.room hp.layers).2
  have hv (t) (ht : t ≤ 2) : sel (slope r) l t = sel (slope r) h t := by
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
    · rw [sel_zero,sel_zero]
    · exact hp.first_sym q hr hc
    exact hp.second_sym q hr hc he hs
  have hf : ∀ j, Flat r (gap l h u v) ((mark a (delta l h u v)).coeff j) :=
    fun j t ht => q.mark_prec hr hc (by omega) he (hv t ht) _
  have h' := Flat.eval hf (-tailQ x)
  rw [mark_eval,delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,map_mul,
    (HFT.forest_low q.smallR).subst_eq,other_product q.right,← mul_neg_one] at h'
  exact (h'.cancel (by simp) (starts_zero.mpr (by simp [layer]))).cancel
    (Connected.pderiv_forest (fun z hz => hc z (by simp [hz]))) (forest_start _)

end StanleyM3.M3
