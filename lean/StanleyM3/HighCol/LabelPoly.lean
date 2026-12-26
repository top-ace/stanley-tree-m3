module
public import StanleyM3.HighCol.Trajectory

/-! The label polynomials differ by a constant. If all labels lie in
{0,…,m−1}, their common derivative times the product over these m possible
labels is divisible by both polynomials. A nonzero constant difference
would make the polynomials coprime, contradicting the degree bound. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Free Book)
variable {a k i j n m w ε η s c : ℕ} {d : ℕ → ℕ} {Z β α : ℚ}
variable {l h u v : Multiset RTree}

def labels (k : ℕ) (l : Multiset RTree) : ℚ[X] :=
  (l.map fun x => X + C (label k x : ℚ)).prod

theorem labels_cons (k : ℕ) (x : RTree) (l : Multiset RTree) :
    labels k (x ::ₘ l) = (X + C (label k x : ℚ)) * labels k l := by simp [labels]

theorem labels_degree (k : ℕ) (l : Multiset RTree) :
    (labels k l).natDegree = l.card ∧ labels k l ≠ 0 := by
  induction l using Multiset.induction_on with
  | empty => simp [labels]
  | cons x l ih =>
    rw [labels_cons, natDegree_mul (X_add_C_ne_zero _) ih.2, natDegree_X_add_C, ih.1,
      Multiset.card_cons, add_comm]
    exact ⟨rfl, mul_ne_zero (X_add_C_ne_zero _) ih.2⟩

theorem labels_eval (k : ℕ) (l : Multiset RTree) (β : ℚ) :
    (labels k l).eval β = (l.map fun x => (label k x : ℚ) + β).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [labels]
  | cons x l ih =>
    rw [labels_cons, eval_mul, eval_add, eval_X, eval_C, add_comm, ih,
      Multiset.map_cons, Multiset.prod_cons]

theorem labels_constant (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1) :
    labels k l - labels k h = C ((sectionPoly a k ε d m l h 0).eval 1) := by
  apply Polynomial.funext
  intro β
  rw [eval_sub, eval_C, section_value q b hk 0 (-β), labels_eval, labels_eval]
  rw [show branchLin k ε 0 (-β) = fun x => (label k x : ℚ) + β by
    funext x; simp [branchLin]]

theorem constant_ne (hx : ∃ x, x ∈ l)
    (hd : ∀ x ∈ l, ∀ y ∈ h, label k y ≠ label k x)
    (he : labels k l - labels k h = C α) : α ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := hx
  rw [h0, map_zero, sub_eq_zero] at he
  have hv := congrArg (eval (-(label k x : ℚ))) he
  rw [labels_eval, labels_eval] at hv
  have ht : (h.map fun y => (label k y : ℚ) + -(label k x : ℚ)).prod = 0 := by
    rw [← hv, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨x, hx, add_neg_cancel _⟩
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp ht)
  rw [← sub_eq_add_neg, sub_eq_zero] at hxy
  exact hd x hx y hy (Nat.cast_injective hxy)

def cover (m : ℕ) : ℚ[X] := ∏ i ∈ Finset.range m, (X + C (i : ℚ))

theorem cover_degree (m : ℕ) : (cover m).natDegree = m ∧ cover m ≠ 0 := by
  induction m with
  | zero => simp [cover]
  | succ m ih =>
    rw [show cover (m+1) = cover m * (X+C (m : ℚ)) by simp [cover, Finset.prod_range_succ],
      natDegree_mul ih.2 (X_add_C_ne_zero _), ih.1, natDegree_X_add_C]
    exact ⟨rfl, mul_ne_zero ih.2 (X_add_C_ne_zero _)⟩

theorem labels_dvd (hm : ∀ x ∈ l, label k x < m) :
    labels k l ∣ cover m * derivative (labels k l) := by
  induction l using Multiset.induction_on with
  | empty => simp [labels]
  | @cons x l ih =>
    have hx := hm x (Multiset.mem_cons_self ..)
    have hd : X+C (label k x : ℚ) ∣ cover m :=
      Finset.dvd_prod_of_mem (fun i : ℕ => X+C (i : ℚ)) (Finset.mem_range.mpr hx)
    have hs := ih (fun z hz => hm _ (Multiset.mem_cons_of_mem hz))
    rw [labels_cons, derivative_mul, mul_add]
    apply dvd_add
    · rw [← mul_assoc]
      exact mul_dvd_mul (dvd_mul_of_dvd_left hd _) dvd_rfl
    rw [mul_left_comm]
    exact mul_dvd_mul dvd_rfl hs

theorem labels_room (q : M3.Pair a m s l h u v)
    (he : labels k l - labels k h = C α) (hn : α ≠ 0) : m*k < a := by
  by_contra! hmk
  have hb (x : RTree) (hx : x ∈ l+h) : label k x < m := by
    have h₀ := packing x k
    rw [q.maximal _ hx] at h₀
    by_contra! hh
    exact h₀.not_ge (hmk.trans (Nat.mul_le_mul_right k hh))
  have hd : derivative (labels k l) = derivative (labels k h) := by
    have := congrArg derivative he
    rwa [map_sub, derivative_C, sub_eq_zero] at this
  have hc : IsCoprime (labels k l) (labels k h) := by
    refine ⟨C α⁻¹, -C α⁻¹, ?_⟩
    rw [show C α⁻¹ * labels k l + -C α⁻¹ * labels k h = C α⁻¹ * (labels k l-labels k h)
      by ring, he, ← map_mul, inv_mul_cancel₀ hn, map_one]
  have hv := hc.mul_dvd (labels_dvd (fun x hx => hb x (Multiset.mem_add.mpr (.inl hx))))
    (by rw [hd]; exact labels_dvd fun x hx => hb x (Multiset.mem_add.mpr (.inr hx)))
  have hl := labels_degree k l
  have hr := labels_degree k h
  have h₀ : (labels k l).natDegree ≠ 0 := by rw [hl.1, q.lenL]; have := q.three; omega
  have hdeg := natDegree_le_of_dvd hv
    (mul_ne_zero (cover_degree m).2 (derivative_ne_zero.mpr h₀))
  rw [natDegree_mul hl.2 hr.2, natDegree_mul (cover_degree m).2 (derivative_ne_zero.mpr h₀),
    natDegree_derivative, hl.1, hr.1, q.lenL, q.lenR, (cover_degree m).1] at hdeg
  have := q.three
  omega

theorem labels_values (he : labels k l - labels k h = C α) (β : ℚ) :
    (l.map fun x => (label k x : ℚ) + β).prod -
      (h.map fun x => (label k x : ℚ) + β).prod = α := by
  have := congrArg (eval β) he
  rwa [eval_sub, eval_C, labels_eval, labels_eval] at this

theorem labels_scale (q : M3.Pair a m s l h u v) (he : labels k l - labels k h = C α)
    (β Z : ℚ) :
    (l.map fun x => ((label k x : ℚ)+β)*Z).prod -
      (h.map fun x => ((label k x : ℚ)+β)*Z).prod = α*Z^m := by
  rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const', Multiset.map_const',
    Multiset.prod_replicate, Multiset.prod_replicate, q.lenL, q.lenR, ← sub_mul, labels_values he]

theorem section_eval (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1)
    (he : labels k l - labels k h = C α) (Z : ℚ) :
    (sectionPoly a k ε d m l h Z).eval 1 = α * (1+Z)^m := by
  have hf : branchLin k ε Z (ε*Z) = fun x => ((label k x : ℚ)+0)*(1+Z) := by
    funext x
    unfold branchLin
    ring
  rw [section_value q b hk Z (ε*Z), hf, labels_scale q he]

theorem section_top (q : M3.Pair a m s l h u v)
    (b : Book a m s k l h u v d m ε η) (hk : d k = 1)
    (he : labels k l - labels k h = C α) (Z : ℚ) :
    (sectionPoly a k ε d m l h Z).coeff m = α * Z^m := by
  have hl := beam_forest_edge b.free hk q.left
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inl hx))) Z q.lenL.le
  have hr := beam_forest_edge b.free hk q.right
    (fun x hx => b.counts x (Multiset.mem_add.mpr (.inr hx))) Z q.lenR.le
  rw [q.lenL, ite_eq_left rfl] at hl
  rw [q.lenR, ite_eq_left rfl] at hr
  rw [sectionPoly, M3.core, map_sub, coeff_sub, coeff_sub, hl, hr, labels_scale q he]

end StanleyM3.HighCol
