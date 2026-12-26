module
public import StanleyM3.M3.Global

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_pow pderiv_comm)
variable {t : ℕ} {f : R → R}

def raise (d i : ℕ) (f : R → R) (F : R) :=
  d * pderiv i F * f F - F * pderiv i (f F)

theorem Rule.raise (h : Rule f d) (i : ℕ) :
    Rule (M3.raise d i f) (d+1) := by
  intro F G
  by_cases hd : d = 0
  · subst d; simp only [M3.raise,h F G,pow_zero,map_add,mul_one,zero_mul,
      Nat.cast_zero,zero_add,pow_one];ring
  simp only [M3.raise,h F G,pderiv_mul,map_add,pderiv_pow]
  conv_lhs =>
    rw [show F^d = F^(d-1)*F from (pow_sub_one_mul hd _).symm,
      show G^d = G^(d-1)*G from (pow_sub_one_mul hd _).symm]
  rw [pow_succ,pow_succ,show F^d = F^(d-1)*F from (pow_sub_one_mul hd _).symm,
    show G^d = G^(d-1)*G from (pow_sub_one_mul hd _).symm]
  ring

/-- A logarithmic derivative with j marks, t of them at size r. -/
structure Formula (a r j t : ℕ) (f : R → R) : Prop where
  rule : Rule f j
  loss : ∀ {n F G}, Agree n F G → Agree (n-j*a) (f F) (f G)
  value : ∀ x : RTree, x.order = a →
    f x.Q = ((j-1).factorial:R) * slope r x^t

theorem Formula.base (a r : ℕ) : Formula a r 1 0 (pderiv a) where
  rule := deriv_rule _
  loss := fun h => by rw [one_mul];exact h.pd a
  value := fun x hx => by rw [top_deriv hx];simp

theorem Formula.other (hr : r ≤ a) : Formula a r 1 1 (pderiv r) where
  rule := deriv_rule _
  loss := fun h => by rw [one_mul];exact (h.pd r).mono (by omega)
  value := fun x _ => by simp [slope]

theorem Formula.step (h : Formula a r j t f) (hi : r ≤ i) (hi' : i ≤ a)
    (hh : a < 2*r) (hj : 0 < j)
    (hc : ∀ x : RTree, x.order = a → slope i x = slope r x^k) :
    Formula a r (j+1) (t+k) (raise j i f) where
  rule := h.rule.raise i
  loss := by
    intro n F G he
    simp only [Nat.succ_mul, M3.raise]
    exact (((Agree.refl _ _).mul ((he.pd i).mono (by omega))).mul
      ((h.loss he).mono (by omega))).sub ((he.mono (by omega)).mul
        (((h.loss he).pd i).mono (by omega)))
  value := by
    intro x hx
    have hv : pderiv i (slope r x) = 0 := slope_zeroth hx hh hi
    have h₀ : pderiv i (((j-1).factorial:R) * slope r x ^ t) = 0 := by
      rw [pderiv_mul,pderiv_pow,hv]
      simp
    have h₁ : (j.factorial:R) = (j:R)*((j-1).factorial:R) := by
      exact_mod_cast (Nat.mul_factorial_pred hj.ne').symm
    rw [M3.raise,h.value x hx,h₀,show pderiv i x.Q = _ from hc x hx,
      Nat.add_sub_cancel,h₁,pow_add]
    ring

theorem formula_exists (hr : r ≤ a) (hh : a < 2*r) (hj : 0 < j) (ht : t ≤ j) :
    ∃ f, Formula a r j t f := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · exact ⟨_, Formula.base ..⟩
      exact ⟨_, Formula.other hr⟩
    rcases ht.eq_or_lt with e|e
    · subst t
      obtain ⟨f,hf⟩ := ih (by omega) (t:=j) le_rfl
      exact ⟨_,hf.step le_rfl hr hh (by omega) (fun x _ => (pow_one (slope r x)).symm)⟩
    obtain ⟨f,hf⟩ := ih (by omega) (Nat.le_of_lt_succ e)
    exact ⟨_,hf.step hr le_rfl hh (by omega) (k:=0)
      (fun x hx => by rw [pow_zero];exact top_deriv hx)⟩


variable {S : Type} [CommRing S] {π : R →+* S}

theorem factorial_unit (π : R →+* S) (j : ℕ) : IsUnit (π (j.factorial:R)) := by
  have hh := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R:=ℚ) |>.mpr (Nat.factorial_ne_zero j)))
  simpa only [map_natCast] using (hh.map (algebraMap ℚ R)).map π

theorem Precision.log_moment (J : Precision n π) (q : Pair a m s l h u u)
    (hr : r ≤ a) (hh : a < 2*r) (hj : 0 < j) (ht : t ≤ j)
    (hc : j*a+n ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope r x)^t * revQ π x^j) := by
  obtain ⟨f,hf⟩ := formula_exists hr hh hj ht
  have e := (q.cancel rfl).2
  have he := J.eq.mpr ((hf.loss e).mono (show n ≤ _ by omega))
  have eg := J.eq.mpr (e.mono (show n ≤ _ by omega))
  have eq (b : Multiset RTree) : π (f (forest b)) =
      π (forest b)^j * (b.map fun x => π (f x.Q)*revQ π x^j).sum :=
    hf.rule.unit_sum π J.attach _
  rw [eq l,eq h,← eg] at he
  apply Match.cancel (factorial_unit π (j-1))
  refine Match.congr ((J.unit l).pow j |>.mul_left_cancel he) ?_
  intro x hx
  rw [hf.value x (q.maximal x hx),map_mul,map_pow,mul_assoc]

end StanleyM3.M3
