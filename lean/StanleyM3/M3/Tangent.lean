module
public import StanleyM3.M3.Comparison

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)

theorem Agree.pd (h : Agree n F G) (r : ℕ) :
    Agree (n-r) (pderiv r F) (pderiv r G) := by
  intro i hi
  have e := congrArg (pderiv r) (h (i+r) (by omega))
  rwa [Connected.pderiv_layer,Connected.pderiv_layer,ite_eq_left (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel] at e

theorem Agree.vanish_mul (h : Agree n F 0) (g : Agree m G 0) :
    Agree (n+m) (F*G) 0 := by
  simp only [agree_iff,sub_zero] at *
  rw [map_mul,pow_add]
  exact mul_dvd_mul h g

theorem Agree.vanish_left (h : Agree n F 0) (G : R) : Agree n (F*G) 0 := by
  simpa using h.mul (Agree.refl _ G)

theorem Agree.vanish_right (h : Agree n F 0) (G : R) : Agree n (G*F) 0 := by
  rw [mul_comm]; exact h.vanish_left G

theorem Agree.vanish_add (h : Agree n F 0) (g : Agree n G 0) : Agree n (F+G) 0 := by
  simpa using h.add g

theorem Agree.vanish_neg (h : Agree n F 0) : Agree n (-F) 0 := by
  simpa using (Agree.refl n 0).sub h

theorem mul_vanish (h : Agree n F 0) (g : Agree m A B) :
    Agree (n+m) (F*A) (F*B) := by
  rw [← agree_sub,← mul_sub]
  exact h.vanish_mul (agree_sub.mpr g)

/-- Logarithmic derivative with a prescribed constant term, expressed
without inverting the polynomial. -/
def Tangent (r n b : ℕ) (F : R) := Agree n F 0 ∧ Agree (n+1) (pderiv r F) (b • F)

theorem Tangent.mul (h : Tangent r n i F) (g : Tangent r m j G) :
    Tangent r (n+m) (i+j) (F*G) := by
  have hl := mul_vanish g.1 h.2
  have hr := mul_vanish h.1 g.2
  rw [mul_comm G,mul_comm G (i • F),show m+(n+1) = n+m+1 by omega] at hl
  rw [show n+(m+1) = n+m+1 by omega] at hr
  refine ⟨h.1.vanish_mul g.1,?_⟩
  rw [pderiv_mul,add_smul,← smul_mul_assoc,← mul_smul_comm]
  exact hl.add hr

theorem Tangent.product {ι : Type} {s : Multiset ι} {f : ι → R} {n b : ι → ℕ}
    (h : ∀ i ∈ s, Tangent r (n i) (b i) (f i)) :
    Tangent r (s.map n).sum (s.map b).sum (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero,Tangent,
      MvPolynomial.pderiv_one,zero_smul]
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,Agree.refl _ _⟩
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Tangent.zero (h : Tangent r n i F) (hs : Starts n F)
    (hv : Agree (n+1) (pderiv r F) 0) : i = 0 := by
  have e := agree_zero.mp (h.2.symm.trans hv) n (by omega)
  rw [layer,nsmul_eq_mul,map_mul,map_natCast,Polynomial.coeff_natCast_mul] at e
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hs.2)

theorem derivative_power (h : Agree 1 (pderiv r A) 0) (n : ℕ) :
    Agree 1 (pderiv r (A^n)) 0 := by
  induction n with
  | zero => rw [pow_zero,MvPolynomial.pderiv_one]; exact Agree.refl _ _
  | succ n ih =>
    rw [pow_succ,pderiv_mul]
    exact (ih.vanish_left _).vanish_add (h.vanish_right _)

end StanleyM3.M3
