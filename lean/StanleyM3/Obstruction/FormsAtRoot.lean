module
public import StanleyM3.Obstruction.Block
public import StanleyM3.Obstruction.LinearMark

/-! The forced linear and quadratic forms in the original ring. Their
images at P=1 and U=v/β are y+v and the polynomial g of the obstruction. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial
open scoped Polynomial.Bivariate
variable {w : Window} {β : ℚ}

def line (w : Window) (β : ℚ) : R :=
  p w.k * (1 + p (w.a-w.k)) + MvPolynomial.C β * p w.r

def quadratic (w : Window) (β δ lam : ℚ) : R :=
  MvPolynomial.C δ * p w.k^2 + MvPolynomial.C lam * p w.k * (MvPolynomial.C β * p w.r) +
    MvPolynomial.C (((w.n+1:ℕ):ℚ)/2) * (MvPolynomial.C β * p w.r)^2

theorem rootMap_x (w : Window) :
    rootMap w (p w.a) = MvPolynomial.C (x₀ w.ε) := by
  rw [rootMap,projectPair_X,ite_eq_left rfl]

theorem rootMap_z (w : Window) :
    rootMap w (p (w.a-w.k)) = MvPolynomial.C (X-1) := by
  rw [rootMap,projectPair_X,ite_eq_right w.diff.symm,ite_eq_left rfl]

theorem rootMap_fixed (w : Window) {i : ℕ} (hi : i ≠ w.a) (hz : i ≠ w.a-w.k) :
    rootMap w (p i) = MvPolynomial.X i := by
  rw [rootMap,projectPair_X,ite_eq_right hi,ite_eq_right hz]

theorem rootMap_origin (w : Window) :
    rootMap w (-factor w w.ε) = rootMap w (p w.a) := by
  rw [rootMap_x,factor]
  cases w.ε <;> simp [x₀,rootMap_z]
  ring

theorem rootMap_subst (w : Window) (F : R) :
    rootMap w (subst w.a (-factor w w.ε) F) = rootMap w F := by
  have he : (rootMap w).comp (subst w.a (-factor w w.ε)) = rootMap w := by
    apply MvPolynomial.algHom_ext
    intro i
    change rootMap w (subst _ _ (p i)) = rootMap w (p i)
    by_cases hi : i = w.a
    · rw [hi,subst_at,rootMap_origin]
    rw [subst_ne _ hi]
  exact DFunLike.congr_fun he F

theorem gather_subst (w : Window) (β : ℚ) (F : R) :
    gather w β (subst w.a (-factor w w.ε) F) = gather w β F := by
  rw [gather_apply,gather_apply,rootMap_subst]

theorem gather_k (w : Window) (β : ℚ) : gather w β (p w.k) = 1 := by
  have := w.half
  rw [gather_apply,rootMap_fixed _ (by omega) (by omega),channel,projectPair_X,ite_eq_left rfl,
    map_one]

theorem gather_r (w : Window) (β : ℚ) :
    gather w β (p w.r) = MvPolynomial.C (C (C β⁻¹) * Y) := by
  have := w.ra
  rw [gather_apply,rootMap_fixed _ (by omega) (by omega),channel,projectPair_X,
    ite_eq_right w.kne.symm,ite_eq_left rfl]

theorem gather_rat (w : Window) (β a : ℚ) :
    gather w β (MvPolynomial.C a) = MvPolynomial.C (C (C a)) := by
  simp [gather_apply,rootMap,projectPair,channel]

theorem gather_z (w : Window) (β : ℚ) :
    gather w β (p (w.a-w.k)) = MvPolynomial.C (C (X-1)) := by
  rw [gather_apply,rootMap_z]
  simp [channel,projectPair]

theorem gather_beta (w : Window) (hβ : β ≠ 0) :
    gather w β (MvPolynomial.C β * p w.r) = MvPolynomial.C (Y : ℚ[X][Y]) := by
  rw [map_mul,gather_rat,gather_r,← map_mul,← mul_assoc,← map_mul,← map_mul,
    mul_inv_cancel₀ hβ,map_one,map_one,one_mul]

theorem gather_line (w : Window) (hβ : β ≠ 0) :
    gather w β (line w β) = MvPolynomial.C (Y + C X) := by
  rw [line,map_add,gather_beta _ hβ,map_mul,gather_k,one_mul,map_add,map_one,gather_z]
  simp only [map_sub,map_one,map_add]
  ring

theorem gather_quadratic (w : Window) (hβ : β ≠ 0) (δ lam : ℚ) :
    gather w β (quadratic w β δ lam) =
      MvPolynomial.C ((quad w.n δ lam).map C) := by
  rw [quadratic,map_add,map_add,map_mul,map_pow,gather_k,one_pow,mul_one,
    map_mul,gather_beta _ hβ,map_mul,gather_k,mul_one,map_mul,map_pow,gather_beta _ hβ]
  simp only [gather_rat,quad,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,map_add,map_mul,map_pow]

theorem column_swap (P : ℚ[X]) (n j : ℕ) :
    (P.map C * (Y+C X)^n).coeff j = column P n j := by
  rw [column,slice,map_mul,Bivariate.swap_C,map_pow,map_add,Bivariate.swap_Y,
    Bivariate.swap_X,add_comm Y]

theorem lower_swap (J E : ℚ[X]) (n : ℕ) (δ lam : ℚ) (j : ℕ) :
    (E.map C * (Y+C X)^(n+1) - J.map C * (quad n δ lam).map C * (Y+C X)^n).coeff j =
      lower J E n δ lam j := by
  rw [coeff_sub,← Polynomial.map_mul,column_swap,column_swap,lower]

theorem end_column {P : ℚ[X]} {b n : ℕ} (hp : P.natDegree ≤ b) :
    (P.map C * (Y+C X)^n).coeff (b+n) = C (P.coeff b) := by
  rw [column_swap]
  have hd : (column P n (b+n)).natDegree ≤ 0 := column_diagonal hp le_rfl
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),column_coeff,Nat.sub_zero,
    coeff_mul_X_pow,Nat.choose_zero_right,Nat.cast_one,mul_one]

theorem quad_two (n : ℕ) (δ lam : ℚ) : (quad n δ lam).coeff 2 = ((n+1:ℕ):ℚ)/2 := by
  simp [quad]

end StanleyM3.Obstruction
