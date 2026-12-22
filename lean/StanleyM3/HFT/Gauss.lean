module
public import StanleyM3.HFT.Columns
public import Mathlib.RingTheory.Polynomial.GaussLemma
@[expose] public section
noncomputable section
namespace StanleyM3.HFT
open Polynomial
variable {A K F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [Field K] [CommRing F] [IsDomain F]

/-- An integral polynomial vanishing at v supplies a primitive irreducible
equation. Here V is already the translated top variable -U. -/
theorem primitive_factor (π : A →+* K) (inj : Function.Injective π) (v : K)
    (a : A[X]) (ha : a ≠ 0) (ea : (a.map π).eval v = 0) :
    ∃ g : A[X], Irreducible g ∧ g.IsPrimitive ∧ 0 < g.natDegree ∧
      g ∣ a ∧ (g.map π).eval v = 0 := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (ha rfl).elim
  | unit a hu =>
    exact ((hu.map ((evalRingHom v).comp (mapRingHom π))).ne_zero ea).elim
  | mul a g ha' hg ih =>
    rw [Polynomial.map_mul,eval_mul] at ea
    rcases mul_eq_zero.mp ea with e|e
    · have hd : g.natDegree ≠ 0 := by
        intro h
        have hc := eq_C_of_natDegree_eq_zero h
        rw [hc,Polynomial.map_C,eval_C] at e
        have hz := inj (e.trans (map_zero π).symm)
        exact hg.ne_zero (by rw [hc,hz,map_zero])
      exact ⟨g,hg,hg.isPrimitive hd,Nat.pos_of_ne_zero hd,dvd_mul_right _ _,e⟩
    · obtain ⟨g',h1,h2,h3,h4,h5⟩ := ih ha' e
      exact ⟨g',h1,h2,h3,dvd_mul_of_dvd_right h4 _,h5⟩

/-- Gauss's lemma, with no reduction of a fraction modulo a prime. -/
theorem gauss_dvd (π : A →+* K) (inj : Function.Injective π) (v : K)
    {g b : A[X]} (hg : Irreducible g) (hp : g.IsPrimitive)
    (eg : (g.map π).eval v = 0) (eb : (b.map π).eval v = 0) : g ∣ b := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid A)
  let ι := algebraMap A (FractionRing A)
  let ρ : FractionRing A →+* K := IsFractionRing.lift inj
  have eq : ρ.comp ι = π := RingHom.ext (IsFractionRing.lift_algebraMap inj)
  apply hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A)
  by_contra h
  have hi : Irreducible (g.map ι) := hp.irreducible_iff_irreducible_map_fraction_map.mp hg
  have hc := (hi.coprime_iff_not_dvd.mpr h).map ((evalRingHom v).comp (mapRingHom ρ))
  change IsCoprime (((g.map ι).map ρ).eval v) (((b.map ι).map ρ).eval v) at hc
  rw [Polynomial.map_map,Polynomial.map_map,eq,eg,eb] at hc
  exact (hc.isUnit_of_dvd (dvd_refl _)).ne_zero rfl

theorem gauss_exclude (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    (a b : A[X]) (q : ℕ) (ha : a.natDegree ≤ q)
    (hl : (a.map φ).coeff q ≠ 0) (hc : IsCoprime (a.map φ) (b.map φ))
    (v : K) (ea : (a.map π).eval v = 0) (eb : (b.map π).eval v = 0) : False := by
  have hn : a.map φ ≠ 0 := by intro e; rw [e,coeff_zero] at hl; contradiction
  have hn' : a ≠ 0 := by intro e; rw [e,Polynomial.map_zero] at hn; contradiction
  obtain ⟨g,hg,hp,hd,hga,eg⟩ := primitive_factor π inj v a hn' ea
  have hgb := gauss_dvd π inj v hg hp eg eb
  have hu := hc.isUnit_of_dvd' (map_dvd (mapRingHom φ) hga) (map_dvd (mapRingHom φ) hgb)
  have hz : (g.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have he := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans ha) hl
  obtain ⟨d,rfl⟩ := hga
  have hdn := right_ne_zero_of_mul hn'
  rw [natDegree_mul hg.ne_zero hdn] at ha
  rw [Polynomial.map_mul] at hn he
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), hz] at he
  have hd' := natDegree_map_le (f := φ) (p := d)
  omega

theorem exclude_gauss (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    {l : A[X]} (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (q i j : ℕ)
    (hb : b.natDegree < l.natDegree * (q+1))
    (hl : (column (l.map φ) (b.map φ) i).coeff q ≠ 0)
    (hc : IsCoprime (column (l.map φ) (b.map φ) i) (column (l.map φ) (b.map φ) j))
    (u : K) (ht : l.map π + C u ∣ b.map π) : False := by
  rw [← column_map hm hd] at hl
  rw [← column_map hm hd, ← column_map hm hd] at hc
  apply gauss_exclude π inj φ _ _ q (column_bound hm hd b q hb i) hl hc (-u)
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht

end StanleyM3.HFT
