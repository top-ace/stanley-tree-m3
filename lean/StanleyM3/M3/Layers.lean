module
public import StanleyM3.HFT.Reduction

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

/-- Equality of all original layers of weights strictly below n. -/
def Agree (n : ℕ) (F G : R) := ∀ i < n, layer F i = layer G i

def Starts (n : ℕ) (F : R) := Agree n F 0 ∧ layer F n ≠ 0

def first (F : R) : ℕ := (wt F).natTrailingDegree

theorem wt_ne (h : F ≠ 0) : wt F ≠ 0 := fun e => h (by rw [← wt_one F,e,eval_zero])

theorem starts (h : F ≠ 0) : Starts (first F) F := by
  refine ⟨fun i hi => ?_,trailingCoeff_ne_zero.mpr (wt_ne h)⟩
  rw [layer,layer,map_zero,coeff_zero]
  exact coeff_eq_zero_of_lt_natTrailingDegree hi

theorem agree_iff : Agree n F G ↔ X^n ∣ wt (F-G) := by
  simp only [Agree,layer,X_pow_dvd_iff,map_sub,coeff_sub,sub_eq_zero]

theorem Agree.refl (n : ℕ) (F : R) : Agree n F F := fun _ _ => rfl
theorem Agree.symm (h : Agree n F G) : Agree n G F := fun i hi => (h i hi).symm
theorem Agree.trans (h : Agree n F G) (k : Agree n G H) : Agree n F H :=
  fun i hi => (h i hi).trans (k i hi)
theorem Agree.mono (h : Agree n F G) (le : k ≤ n) : Agree k F G :=
  fun i hi => h i (hi.trans_le le)

theorem Agree.add (h : Agree n F G) (k : Agree n A B) : Agree n (F+A) (G+B) := by
  intro i hi
  simp only [layer,map_add,coeff_add]
  exact congrArg₂ (· + ·) (h i hi) (k i hi)

theorem Agree.sub (h : Agree n F G) (k : Agree n A B) : Agree n (F-A) (G-B) := by
  intro i hi
  simp only [layer,map_sub,coeff_sub]
  exact congrArg₂ (· - ·) (h i hi) (k i hi)

theorem Agree.mul (h : Agree n F G) (k : Agree n A B) : Agree n (F*A) (G*B) := by
  rw [agree_iff,show F*A-G*B = (F-G)*A+G*(A-B) by ring,map_add,map_mul,map_mul]
  exact dvd_add (dvd_mul_of_dvd_left (agree_iff.mp h) _) (dvd_mul_of_dvd_right (agree_iff.mp k) _)

theorem agree_zero : Agree n F 0 ↔ ∀ i < n, layer F i = 0 := by
  simp [Agree,layer]

theorem agree_sub : Agree n (F-G) 0 ↔ Agree n F G := by simp [agree_iff]

theorem Agree.eq_of_bound (h : Agree n F G) (hF : (wt F).natDegree < n)
    (hG : (wt G).natDegree < n) : F = G := by
  rw [StanleyM3.expand hF,StanleyM3.expand hG]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

theorem Agree.le_first (h : Agree n F 0) (hf : F ≠ 0) : n ≤ first F :=
  le_of_not_gt fun lt => (starts hf).2 (agree_zero.mp h _ lt)

theorem Starts.ne (h : Starts n F) : F ≠ 0 := by
  rintro rfl
  exact h.2 (by simp [layer])

theorem Starts.first_eq (h : Starts n F) : first F = n :=
  le_antisymm (natTrailingDegree_le_of_ne_zero h.2) (h.1.le_first h.ne)

theorem starts_iff : Starts n F ↔ F ≠ 0 ∧ first F = n := by
  exact ⟨fun h => ⟨h.ne,h.first_eq⟩, fun ⟨h,e⟩ => e ▸ starts h⟩

theorem starts_zero : Starts 0 F ↔ layer F 0 ≠ 0 :=
  ⟨And.right,fun h => ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,h⟩⟩

theorem Starts.mul (h : Starts n F) (k : Starts m G) : Starts (n+m) (F*G) := by
  refine starts_iff.mpr ⟨mul_ne_zero h.ne k.ne,?_⟩
  rw [← h.first_eq,← k.first_eq,first,map_mul,natTrailingDegree_mul (wt_ne h.ne) (wt_ne k.ne)]
  rfl

theorem Starts.neg (h : Starts n F) : Starts n (-F) := by
  rw [starts_iff,neg_ne_zero,first,map_neg,natTrailingDegree_neg]
  exact ⟨h.ne,h.first_eq⟩

theorem Starts.congr (h : Starts n F) (g : Agree (n+1) F G) : Starts n G :=
  ⟨(g.symm.mono (Nat.le_succ _)).trans h.1,by rw [← g n (by omega)]; exact h.2⟩

theorem Starts.pow (h : Starts n F) (k : ℕ) : Starts (n*k) (F^k) := by
  induction k with
  | zero => simp [starts_zero,layer]
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem Agree.cancel (h : Agree n (F*H) (G*H)) (hH : Starts 0 H) : Agree n F G := by
  by_cases e : F = G
  · exact e ▸ Agree.refl _ _
  have he := starts (sub_ne_zero.mpr e)
  have hi := he.mul hH
  exact agree_sub.mp (he.1.mono (by
    have h₀ := agree_sub.mpr h
    rw [← sub_mul] at h₀
    have := h₀.le_first hi.ne
    rwa [hi.first_eq,add_zero] at this))

theorem forest_start (l : Multiset RTree) : Starts 0 (forest l) :=
  starts_zero.mpr (by rw [(forest_bound l).2];exact one_ne_zero)

theorem forest_add (l u : Multiset RTree) : forest (l+u) = forest l * forest u := by
  simp [forest]

theorem total_add (l u : Multiset RTree) : total (l+u) = total l + total u := by
  simp [total]

theorem total_equal (h : ∀ x ∈ l, x.order = a) : total l = l.card*a := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    rw [total_cons,h _ (by simp),ih (fun y hy => h y (by simp [hy])),Multiset.card_cons,
      Nat.succ_mul,add_comm]

end StanleyM3.M3
