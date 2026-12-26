module
public import StanleyM3.Connected.DirectData

/-! First and second variations of a product of affine factors. The
polynomial G²-FH is a sum of squares: adding one factor f+Zg changes
it to (gF)² + f²(G²-FH). This works directly over ℚ[t]. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial
variable {m d w n : ℕ} {F G H f g : ℚ[X]} {p : Prop}

def Shorter (F : ℚ[X]) (n : ℕ) : Prop := F = 0 ∨ F.natDegree < n

theorem Shorter.le (h : Shorter F n) : F.natDegree ≤ n := by
  rcases h with h|h
  · simp [h]
  exact h.le

theorem Shorter.coeff (h : Shorter F n) : F.coeff n = 0 := by
  rcases h with h|h
  · simp [h]
  exact coeff_eq_zero_of_natDegree_lt h

theorem Shorter.add (h : Shorter F n) (k : Shorter G n) : Shorter (F+G) n := by
  rcases h with h|h
  · rwa [h,zero_add]
  rcases k with k|k
  · rw [k,add_zero]; exact .inr h
  exact .inr ((natDegree_add_le _ _).trans_lt (max_lt h k))

theorem Shorter.left (h : Shorter G n) (hf : f.natDegree ≤ w) :
    Shorter (f*G) (w+n) := by
  rcases h with h|h
  · exact .inl (by rw [h,mul_zero])
  exact .inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hf h))

/-- Product estimates. The final proposition records that all individual
first variations vanish. -/
structure ProductBounds (d m n : ℕ) (F G H : ℚ[X]) (p : Prop) : Prop where
  ne : F ≠ 0
  deg : F.natDegree = n
  strict : Shorter G n
  upper : H.natDegree ≤ n
  full : X^(m*d) ∣ F
  missingFactor : X^((m-1)*d) ∣ G
  nonneg : ∀ t : ℚ, 0 ≤ (G^2 - F*H).eval t
  rigid : G^2 - F*H = 0 → p

theorem product_empty (d : ℕ) (h : p) :
    ProductBounds d 0 0 1 0 0 p := by
  exact ⟨one_ne_zero,natDegree_one,.inl rfl,by simp,by simp,by simp,by simp,fun _ => h⟩

theorem square_split (f g F G H : ℚ[X]) :
    (g*F+f*G)^2 - (f*F)*(2*(g*G)+f*H) = (g*F)^2 + f^2*(G^2-F*H) := by ring

theorem square_rigid (h : ProductBounds d m n F G H p) (hf : f ≠ 0)
    (he : (g*F)^2 + f^2*(G^2-F*H) = 0) : g = 0 ∧ p := by
  have hg : g*F = 0 := by
    apply Polynomial.funext
    intro t
    have e := congrArg (eval t) he
    rw [eval_add,eval_mul,eval_pow,eval_pow,eval_zero] at e
    rw [eval_zero]
    exact sq_eq_zero_iff.mp (le_antisymm
      (by have := mul_nonneg (sq_nonneg (f.eval t)) (h.nonneg t); linarith)
      (sq_nonneg _))
  rw [hg,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  exact ⟨(mul_eq_zero.mp hg).resolve_right h.ne,
    h.rigid ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hf))⟩

theorem ProductBounds.cons (h : ProductBounds d m n F G H p)
    (hf : f ≠ 0) (hf' : f.natDegree = w) (hd : d < w)
    (hdiv : X^d ∣ f) (hg : g.natDegree ≤ d) :
    ProductBounds d (m+1) (w+n) (f*F) (g*F + f*G) (2*(g*G)+f*H) (g = 0 ∧ p) := by
  refine ⟨mul_ne_zero hf h.ne,by rw [natDegree_mul hf h.ne,hf',h.deg],?_,?_,?_,?_,?_,?_⟩
  · apply Shorter.add _ (h.strict.left hf'.le)
    exact .inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le
      (hg.trans_lt hd) h.deg.le))
  · apply natDegree_add_le_of_degree_le
    · rw [two_mul]
      apply natDegree_add_le_of_degree_le <;>
        exact natDegree_mul_le.trans (Nat.add_le_add (hg.trans hd.le) h.strict.le)
    exact natDegree_mul_le.trans (Nat.add_le_add hf'.le h.upper)
  · rw [Nat.succ_mul,Nat.add_comm,pow_add]
    exact mul_dvd_mul hdiv h.full
  · rw [Nat.add_sub_cancel]
    apply dvd_add (dvd_mul_of_dvd_right h.full _)
    apply dvd_trans _ (mul_dvd_mul hdiv h.missingFactor)
    rw [← pow_add]
    exact pow_dvd_pow _ (by rw [Nat.sub_mul]; omega)
  · intro t
    rw [square_split,eval_add,eval_mul,eval_pow,eval_pow]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (h.nonneg t))
  · rw [square_split]
    exact square_rigid h hf

end StanleyM3.Connected

