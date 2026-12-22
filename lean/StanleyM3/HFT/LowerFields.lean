module
public import StanleyM3.HFT.UnusedStep
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
@[expose] public section
open Polynomial IntermediateField
noncomputable section
namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

abbrev lower (π : R →+* E) (n : ℕ) := IntermediateField.adjoin ℚ ((π ∘ p) '' Set.Icc 1 n)

/-- Injectivity on the unlocalized low-variable polynomial rings. -/
def Independent (π : R →+* E) (r : ℕ) : Prop :=
  ∀ n < r, ∀ a b : R, cut n a = a → cut n b = b → π a = π b → a = b

omit [CharZero E] in
theorem independent_of_factor {f : R} (hf : Factor f r)
    (he : ∀ a, π a = 0 ↔ f ∣ cut r a) : Independent π r := by
  intro n hn a b ha hb h
  have fixed (φ : R →ₐ[ℚ] R) (hp : ∀ i < r, φ (p i) = p i) :
      φ.comp (cut n) = cut n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [cut_p hi.1 hi.2,hp i (by omega)]
    · simp [cut,p,hi]
  have e : cut n (a-b) = a-b := by rw [map_sub,ha,hb]
  have hl : Below r (a-b) := by
    intro φ hp
    have hu := DFunLike.congr_fun (fixed φ hp) (a-b)
    rwa [AlgHom.comp_apply,e] at hu
  have hv : (cut r).comp (cut n) = cut n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [cut_p hi.1 hi.2,cut_p hi.1 (by omega)]
    · simp [cut,p,hi]
  have hh := DFunLike.congr_fun hv (a-b)
  rw [AlgHom.comp_apply,e] at hh
  rw [← sub_eq_zero,← map_sub,he,hh] at h
  exact sub_eq_zero.mp (hf.lower hl h)

theorem low_mem (π : R →+* E) (n : ℕ) (a : R) : π (cut n a) ∈ lower π n := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,RingHom.map_rat_algebraMap]
    exact (lower π n).algebraMap_mem _
  | add a b ha hb => rw [map_add,map_add]; exact add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul,map_mul]
    apply mul_mem ha
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · rw [cut_p hi.1 hi.2]
      exact IntermediateField.subset_adjoin _ _ ⟨i,hi,rfl⟩
    · simp [cut,p,hi]

def coord (π : R →+* E) (n : ℕ) : R →+* lower π n :=
  (π.comp (cut n).toRingHom).codRestrict (lower π n) (low_mem π n)

theorem coord_apply (π : R →+* E) (n : ℕ) (a : R) :
    algebraMap (lower π n) E (coord π n a) = π (cut n a) := rfl

theorem independent_variable (hi : Independent π r) (hn : 1 ≤ h) (hr : h < r) :
    Transcendental (lower π (h-1)) (π (p h)) := by
  let s := Set.Icc 1 (h-1)
  let t := insert h s
  have ht (i : t) : 1 ≤ i.val ∧ i.val ≤ h := by
    rcases i.property with e|e
    · rw [e]; omega
    · change 1 ≤ i.val ∧ i.val ≤ h-1 at e; omega
  have hf (a : MvPolynomial t ℚ) :
      cut h (MvPolynomial.rename Subtype.val a) = MvPolynomial.rename Subtype.val a := by
    have : (cut h).comp (MvPolynomial.rename (Subtype.val : t → ℕ)) =
        MvPolynomial.rename Subtype.val := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,MvPolynomial.rename_X]
      exact cut_p (ht i).1 (ht i).2
    exact DFunLike.congr_fun this a
  have hind : AlgebraicIndepOn ℚ (π ∘ p) t := by
    rw [AlgebraicIndepOn,algebraicIndependent_iff_injective_aeval]
    let φ : R →ₐ[ℚ] E := ⟨π,π.map_rat_algebraMap⟩
    have hh : MvPolynomial.aeval (fun i : t => (π ∘ p) i.val) =
        φ.comp (MvPolynomial.rename Subtype.val) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.rename_X]
      rfl
    rw [hh]
    intro a b e
    exact MvPolynomial.rename_injective _ Subtype.val_injective
      (hi h hr _ _ (hf a) (hf b) e)
  have hh : h ∉ s := by simp [s]; omega
  exact IntermediateField.transcendental_adjoin_iff.mpr
    ((AlgebraicIndepOn.insert_iff hh).mp hind).2

end StanleyM3.HFT.Unused
