module
public import StanleyM3.GeneralMarks.Translation

/-! ## Translation and moments in both sets of coefficients

Higher terms are tested in the very same coordinates as the reported
moments. For the geometric case the encoding is recovered from the
specialized t-polynomial by sending ξ to p₀ and t to p₁ t. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeneralMarks
open Polynomial Finset RTree StanleyM3.Disjoint
open MvPolynomial (pderiv)
open Obstruction (skipCost skipCost_coeff)
variable {a m s c k i : ℕ} {l h u v t : Multiset RTree} {x y : RTree}
variable {χ : R →ₐ[ℚ] R} {d : ℕ → ℕ} {S : Finset ℕ}

theorem raw_base : (base (AlgHom.id ℚ R)).toRingHom = wt.toRingHom := by
  exact RingHom.ext fun F => base_id F

def remember : ℚ[X][X] →+* R[X] :=
  eval₂RingHom (C.comp decode) (C (p 1) * X)

theorem remember_geom : remember.comp geom = (base encode).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have hh : (remember.comp geom).comp MvPolynomial.C =
        (base encode).toRingHom.comp MvPolynomial.C := Subsingleton.elim _ _
    exact RingHom.congr_fun hh a
  intro i
  change remember (geom (p i)) = base encode (p i)
  rw [geom_p,base_p,encode_p,remember,coe_eval₂RingHom,eval₂_mul,eval₂_pow,
    eval₂_C,eval₂_X,RingHom.comp_apply,decode_X,mul_pow,map_mul,map_pow,mul_assoc]

theorem Higher.encode (h : Higher geom t S) :
    Higher (base encode).toRingHom t S := by
  rw [← remember_geom]
  exact Higher.map h remember

theorem raw_of_pair (q : M3.Pair a m s l h u v) (hb : ∀ i ∈ S, d i ≤ k)
    (ha : ∀ x ∈ l+h, ∀ y ∈ l+h, M3.Agree k x.Q y.Q)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, M3.Agree (d i) (pderiv i x.Q) (pderiv i y.Q))
    (hh : Higher wt.toRingHom (l+h) S) :
    Joint l h k m (rawA k) S (rawB d) := by
  have h₀ : Data (AlgHom.id ℚ R) k (l+h) S d := by
    refine ⟨fun _ => wt_p _,hb,fun x hx y hy => base_agree _ (ha x hx y hy),?_,?_⟩
    · intro x hx y hy i hi
      rw [map_sub]
      exact base_agree _ (hc _ hx _ hy _ hi)
    rwa [raw_base]
  have h₁ := alphamom q h₀
  unfold bare slope at h₁
  simp only [base_id] at h₁
  exact h₁

theorem geo_of_pair (q : M3.Pair a m s l h u v) (hb : ∀ i ∈ S, d i ≤ k)
    (ha : ∀ x ∈ l+h, ∀ y ∈ l+h, X^k ∣ geom (x.Q-y.Q))
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, X^(d i) ∣ geom (pderiv i (x.Q-y.Q)))
    (hh : Higher geom (l+h) S) :
    Joint l h k m (geoA k) S (geoB d) := by
  have h₀ : Data encode k (l+h) S d :=
    ⟨encode_pure,hb,fun _ hx _ hy => encode_order (ha _ hx _ hy),
      fun _ hx _ hy _ hi => encode_order (hc _ hx _ hy _ hi),hh.encode⟩
  have h₁ := (alphamom q h₀).map reset
  simp only [bare,slope,skip_map,reset_base] at h₁
  exact h₁

theorem raw_moments (q : Alpha a m s c k l h u v) (hb : ∀ i ∈ S, d i ≤ k)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, M3.Agree (d i) (pderiv i x.Q) (pderiv i y.Q))
    (hh : Higher wt.toRingHom (l+h) S) :
    Joint l h k m (rawA k) S (rawB d) :=
  raw_of_pair q.toPair hb
    (fun _ hx _ hy => q.failure.prefix.qagree q.toPair (by have := q.half; omega) hx hy) hc hh

theorem geo_moments (q : Alpha a m s c k l h u v) (hb : ∀ i ∈ S, d i ≤ k)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, X^(d i) ∣ geom (pderiv i (x.Q-y.Q)))
    (hh : Higher geom (l+h) S) :
    Joint l h k m (geoA k) S (geoB d) := by
  have h₁ := (from_alpha q encode_pure hb
    (fun _ hx _ hy _ hi => encode_order (hc _ hx _ hy _ hi)) hh.encode).map reset
  simp only [bare,slope,skip_map,reset_base] at h₁
  exact h₁

end StanleyM3.GeneralMarks
