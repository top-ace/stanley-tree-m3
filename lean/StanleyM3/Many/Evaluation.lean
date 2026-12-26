module
public import StanleyM3.Many.WindowLaws
public import StanleyM3.Cross.Reattach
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

/-- Keep the weight while evaluating at a rational point. -/
def readAt (τ : ℕ → ℚ) : R →+* T := (mapRingHom (MvPolynomial.eval τ)).comp wt.toRingHom

theorem readAt_coeff (τ : ℕ → ℚ) (F : R) (n) :
    (readAt τ F).coeff n = MvPolynomial.eval τ (layer F n) := coeff_map _ _

theorem readAt_low (τ : ℕ → ℚ) (h : Agree n F 0) : Van n (readAt τ F) :=
  X_pow_dvd_iff.mpr fun i hi => by rw [readAt_coeff,layers_agree h hi,map_zero]

theorem readAt_p (τ : ℕ → ℚ) (i : ℕ) : readAt τ (p i)=C (τ i)*X^i := by
  change (wt (p i)).map _ = _
  rw [wt_p,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    p,MvPolynomial.eval_X]

theorem readAt_deg (τ : ℕ → ℚ) (F : R) : (readAt τ F).natDegree ≤ (wt F).natDegree :=
  natDegree_map_le

def assess (σ : ℕ → T) := MvPolynomial.eval₂Hom C σ

theorem assess_p (σ : ℕ → T) (i : ℕ) : assess σ (p i) = σ i :=
  MvPolynomial.eval₂Hom_X' ..

theorem assess_standard (τ : ℕ → ℚ) : assess (fun i => C (τ i)*X^i) = readAt τ := by
  ext i k
  · simp [assess,readAt,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  · exact congrArg (fun p : T => p.coeff k) ((assess_p (fun i => C (τ i)*X^i) i).trans (readAt_p τ i).symm)

def dye (σ : ℕ → T) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (p 1 ^ i) * (σ i).map MvPolynomial.C

theorem dye_p (σ : ℕ → T) (i : ℕ) :
    dye σ (p i) = C (p 1 ^ i) * (σ i).map MvPolynomial.C := MvPolynomial.aeval_X ..

theorem dye_graded (σ : ℕ → T) : Graded (dye σ) := by
  intro i j
  rw [dye_p,coeff_C_mul,coeff_map,Pure,map_mul,map_pow,wt_p,pow_one,mul_pow,← map_pow,
    map_mul]
  have he (a : ℚ) : wt (MvPolynomial.C a) = C (MvPolynomial.C a) := by
    simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  rw [he];ring

def undye (d : ℕ → ℚ) : R[X] →+* T := mapRingHom (MvPolynomial.eval d)

theorem undye_apply (d : ℕ → ℚ) (P : R[X]) : undye d P=P.map (MvPolynomial.eval d) := rfl

theorem undye_dye (d : ℕ → ℚ) (σ : ℕ → T) (F : R) :
    undye d (dye σ F) = assess (fun i => C (d 1 ^ i)*σ i) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [undye_apply,dye,assess,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hF hG => rw [map_add,map_add,map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,← show p i = MvPolynomial.X i from rfl,dye_p,assess_p,undye_apply,
      Polynomial.map_mul,Polynomial.map_C,map_pow,p,MvPolynomial.eval_X,Polynomial.map_map]
    rw [show (MvPolynomial.eval d).comp MvPolynomial.C = RingHom.id ℚ by ext; simp,Polynomial.map_id]

end StanleyM3.Many
