module
public import StanleyM3.Disjoint.RawMoments

/-! The geometric specialization with a temporary weight marker.
Encoding the coefficient of degree j by p₁ʲ restores its original
weight and permits the same genuine-root comparison as before. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 HFT.High
open MvPolynomial (pderiv)
open Obstruction (skipCost)
variable {a m s c k i j n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {F G : R}

def encode : R →ₐ[ℚ] R := MvPolynomial.aeval fun i => p 0 * p 1^i
def reset : R →+* ℚ[X] := MvPolynomial.eval₂Hom C fun i => if i=0 then X else 1
def decode : ℚ[X] →+* R := eval₂RingHom MvPolynomial.C (p 0)

theorem encode_p (j : ℕ) : encode (p j) = p 0 * p 1^j := MvPolynomial.aeval_X ..
theorem reset_p (j : ℕ) : reset (p j) = if j=0 then X else 1 := MvPolynomial.eval₂Hom_X' ..
theorem decode_X : decode X = p 0 := eval₂_X _ _
theorem decode_C (a : ℚ) : decode (C a) = MvPolynomial.C a := eval₂_C _ _

theorem encode_pure (j : ℕ) : Pure j (encode (p j)) := by
  rw [encode_p,Pure,map_mul,map_pow,wt_p,wt_p,pow_zero,mul_one,pow_one,map_mul,map_pow,mul_pow,
    mul_assoc]

theorem reset_encode (F : R) : reset (encode F) = barR F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [reset,encode,barR]
  | add F G hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,map_mul,hf,encode_p,map_mul,map_pow,reset_p,reset_p,map_mul,bar_p]
    simp

theorem encode_formula (F : R) : encode F = (geom F).eval₂ decode (p 1) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [encode,MvPolynomial.aeval_C,geom,RingHom.comp_apply]
    simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq,barR,decode_C]
  | add F G hf hg => rw [map_add,hf,hg,map_add,eval₂_add]
  | mul_X F i hf =>
    rw [map_mul,hf,encode_p,map_mul,geom_p,eval₂_mul,eval₂_mul,eval₂_C,decode_X,
      eval₂_pow,eval₂_X]

theorem encoded_layer (F : R) (j : ℕ) :
    (base encode F).coeff j = decode ((geom F).coeff j) * p 1^j := by
  rw [base_coeff,encode_formula,geom_coeff]
  change ((wt (layer F j)).map barR).eval₂ _ _ = _
  rw [layer_pure,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]

theorem encode_order (hf : X^n ∣ geom F) : X^n ∣ base encode F := by
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [encoded_layer,X_pow_dvd_iff.mp hf _ hi,map_zero,zero_mul]

theorem encode_zero (hf : geom F = 0) : base encode F = 0 := by
  ext i
  rw [encoded_layer,hf,coeff_zero,map_zero,zero_mul,coeff_zero]

theorem decode_inj : Function.Injective decode := by
  have he (P : ℚ[X]) : reset (decode P) = P := by
    induction P using Polynomial.induction_on' with
    | add F G hf hg => rw [map_add,map_add,hf,hg]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,decode_C,decode_X,map_mul,map_pow,reset_p]
      simp [reset]
  exact Function.LeftInverse.injective (show Function.LeftInverse reset decode from he)

theorem encoded_ne {f : ℚ[X]} (hf : f ≠ 0) (j : ℕ) : decode f * p 1^j ≠ 0 :=
  mul_ne_zero (map_ne_zero_iff decode decode_inj |>.mpr hf) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem reset_base (F : R) : (base encode F).map reset = geom F := by
  ext i
  rw [coeff_map,base_coeff,reset_encode,geom_coeff]

def geoA (k : ℕ) (x : RTree) := skipCost k (geom x.Q)
def geoB (d : ℕ → ℕ) (i : ℕ) (x : RTree) := skipCost (d i) (geom (pderiv i x.Q))

theorem geo_marks (q : Alpha a m s c k l h u v)
    (hb : ∀ i ∈ S, d i ≤ k) (hh : ∀ i ∈ S, a < 3*i)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, X^(d i) ∣ geom (pderiv i (x.Q-y.Q)))
    (hq : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, ∀ j ∈ S,
      geom (pderiv j (pderiv i (x.Q-y.Q))) = 0) :
    Marks encode k (l+h) S d := by
  refine ⟨encode_pure,hb,fun x hx y hy i hi => encode_order (hc _ hx _ hy _ hi),
    fun x hx y hy i hi j hj => encode_zero (hq _ hx _ hy _ hi _ hj),?_⟩
  intro x hx y hy i hi j hj z hz
  have := hh i hi
  have := hh j hj
  have := hh z hz
  have he : a < i+j+z := by omega
  rw [map_sub,map_sub,map_sub,cubic_zero (q.maximal x hx) he (by omega),
    cubic_zero (q.maximal y hy) he (by omega),sub_zero]

theorem geo_moments (q : Alpha a m s c k l h u v)
    (hb : ∀ i ∈ S, d i ≤ k) (hh : ∀ i ∈ S, a < 3*i)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, X^(d i) ∣ geom (pderiv i (x.Q-y.Q)))
    (hq : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, ∀ j ∈ S,
      geom (pderiv j (pderiv i (x.Q-y.Q))) = 0) :
    Joint l h k m (geoA k) S (geoB d) := by
  have ht := (alphamom q (geo_marks q hb hh hc hq)).map reset
  simp only [bare,slope,skip_map,reset_base] at ht
  exact ht

end StanleyM3.Disjoint
