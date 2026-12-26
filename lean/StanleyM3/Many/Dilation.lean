module
public import StanleyM3.Many.Marks

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

def dilate (v : ℚ) : T →+* T := compRingHom (C v * X)

theorem dilate_X (v : ℚ) : dilate v X = C v*X := X_comp

theorem dilate_C (v t : ℚ) : dilate v (C t) = C t := C_comp

theorem Van.dilate {p : T} (h : Van n p) (v : ℚ) : Van n (Many.dilate v p) := by
  have hh := map_dvd (Many.dilate v) h.dvd
  rw [map_pow,dilate_X,mul_pow] at hh
  exact (dvd_mul_left _ _).trans hh

theorem dilate_back {v : ℚ} (hv : v ≠ 0) (p : T) : dilate v (dilate v⁻¹ p) = p := by
  change (p.comp (C v⁻¹*X)).comp (C v*X) = p
  rw [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,inv_mul_cancel₀ hv,
    map_one,one_mul,comp_X]

theorem dilate_find (c : ℚ) (h : k≤r) (hr : 0<r) (p : T) :
    ∃ P : T, dilate c (X^k*P)=C (c^r)*(X^k*p) := by
  by_cases hc : c=0
  · exact ⟨0,by rw [hc,zero_pow hr.ne',map_zero,zero_mul,mul_zero,map_zero]⟩
  refine ⟨C (c^(r-k))*dilate c⁻¹ p,?_⟩
  rw [map_mul,map_mul,map_pow (dilate c),dilate_X,dilate_C,mul_pow,← map_pow,dilate_back hc,
    show c^r= c^k*c^(r-k) by rw [← pow_add,Nat.add_sub_of_le h],map_mul]
  ring

def base (τ : ℕ → ℚ) (i : ℕ) : T := C (τ i)*X^i

theorem base_eval (τ : ℕ → ℚ) (F : R) : assess (base τ) F = readAt τ F := by
  unfold base;rw [assess_standard]

theorem dilate_base (c : ℚ) (τ : ℕ → ℚ) (F : R) :
    assess (fun i => C (c^i)*base τ i) F = dilate c (readAt τ F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [← base_eval]
    simp [assess,dilate_C]
  | add F G hF hG => rw [map_add,map_add,map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,← show p i = MvPolynomial.X i from rfl,assess_p,readAt_p,
      map_mul,dilate_C,map_pow (dilate c),dilate_X,mul_pow,← map_pow,base];ring

theorem perturb_dilated (c : ℚ) (σ : ℕ → T) (w z v : T) (a r b : ℕ) :
    (fun i => C (c^i)*perturb σ a r b w z v i) =
      perturb (fun i => C (c^i)*σ i) a r b (C (c^a)*w) (C (c^r)*z) (C (c^b)*v) := by
  funext i
  simp only [perturb,mul_add,mul_ite,mul_zero]
  split_ifs <;> subst_vars <;> rfl

end StanleyM3.Many
