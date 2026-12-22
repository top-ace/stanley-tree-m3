module
public import StanleyM3.HFT.Separate
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}

omit [CharZero E] in
/-- Transfer to a special fibre, even when the T degree drops. -/
theorem specialize_root {B K S : Type} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    [Field K] [CommRing S] [IsDomain S]
    (ι : B →+* K) (hi : Function.Injective ι) (ρ : K →+* E) (σ : B →+* S)
    {P G : B[X]} (hir : Irreducible (P.map ι))
    (ht : (P.map (ρ.comp ι)).eval t = 0)
    (hn : P.map σ ≠ 0) (hz : (P.map σ).eval 0 = 0)
    (he : (G.map (ρ.comp ι)).eval t = 0) : (G.map σ).eval 0 = 0 := by
  have hp : P ≠ 0 := by intro h; rw [h,Polynomial.map_zero] at hn; contradiction
  obtain ⟨g,hg,hp',hd,⟨b,rfl⟩,eg⟩ := primitive_factor (ρ.comp ι) (ρ.injective.comp hi) t P hp ht
  have hG := gauss_dvd (ρ.comp ι) (ρ.injective.comp hi) t hg hp' eg he
  rw [Polynomial.map_mul] at hir hn hz
  have hb := (hir.isUnit_or_isUnit rfl).resolve_left (fun hu => by
    have he := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_of_injective hi] at he
    omega)
  have hd' := natDegree_eq_zero_of_isUnit hb
  rw [natDegree_map_eq_of_injective hi] at hd'
  have hb' : (b.map σ).eval 0 ≠ 0 := by
    have h := right_ne_zero_of_mul hn
    rw [eq_C_of_natDegree_eq_zero hd',Polynomial.map_C] at h ⊢
    rw [eval_C]
    exact fun e => h (C_eq_zero.mpr e)
  rw [eval_mul] at hz
  obtain ⟨d,rfl⟩ := hG
  rw [Polynomial.map_mul,eval_mul,(mul_eq_zero.mp hz).resolve_right hb',zero_mul]

abbrev Vars (j : ℕ) := ↥(Set.Icc 1 j)
abbrev RingAt (j : ℕ) := MvPolynomial (Vars j) ℚ

def restrictVars (j : ℕ) : R →+* RingAt j :=
  (MvPolynomial.aeval (fun i => if h : 1 ≤ i ∧ i ≤ j then
    (MvPolynomial.X ⟨i,h⟩ : RingAt j) else 0)).toRingHom

def includeVars (j : ℕ) : RingAt j →+* R :=
  (MvPolynomial.rename (R := ℚ) Subtype.val).toRingHom

theorem retract (j : ℕ) : (includeVars j).comp (restrictVars j) = (cut j).toRingHom := by
  let g : ℕ → RingAt j := fun i => if h : 1 ≤ i ∧ i ≤ j then
    MvPolynomial.X ⟨i,h⟩ else 0
  suffices h : (MvPolynomial.rename (R := ℚ) (Subtype.val : Vars j → ℕ)).comp
      (MvPolynomial.aeval g) = cut j by exact congrArg AlgHom.toRingHom h
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
  by_cases hi : 1 ≤ i ∧ i ≤ j
  · simp [g,hi,cut,p]
  simp [g,hi,cut,p]

theorem incl_fixed (a : RingAt j) : cut j (includeVars j a) = includeVars j a := by
  have h : (cut j).comp (MvPolynomial.rename (R := ℚ) (Subtype.val : Vars j → ℕ)) =
      MvPolynomial.rename Subtype.val := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.rename_X]
    exact cut_p i.property.1 i.property.2
  exact DFunLike.congr_fun h a

theorem ci_inj (hi : Independent π r) (hj : j < r) :
    Function.Injective ((coord π j).comp (includeVars j)) := by
  intro a b e
  have hh := congrArg (algebraMap (lower π j) E) e
  rw [RingHom.comp_apply,RingHom.comp_apply,coord_apply,coord_apply,incl_fixed,incl_fixed] at hh
  exact MvPolynomial.rename_injective _ Subtype.val_injective
    (hi j hj _ _ (incl_fixed a) (incl_fixed b) hh)

theorem coord_cut (π : R →+* E) (j : ℕ) :
    (coord π j).comp (cut j).toRingHom = coord π j := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact congrArg (fun b => π b) (cut_nested (le_refl j) a)


def point {S : Type} [CommRing S] (π : R →+* S) (j : ℕ) (t : S) : R[X] →+* S :=
  (evalRingHom t).comp (mapRingHom (π.comp (cut j).toRingHom))

def diagonal (j : ℕ) : R[X] →+* ℚ[X] := point barR j 0

theorem transfer_at (hi : Independent π r) (hj : j < r)
    {P : R[X]} (hir : Irreducible (P.map (coord π j))) (ht : point π j t P = 0)
    (hn : (P.map (cut j).toRingHom).map barR ≠ 0) (hz : diagonal j P = 0)
    {G : R[X]} (he : point π j t G = 0) : diagonal j G = 0 := by
  let ι := (coord π j).comp (includeVars j)
  let ρ := algebraMap (lower π j) E
  let σ := barR.comp (includeVars j)
  have h₁ : ι.comp (restrictVars j) = coord π j := by
    unfold ι
    rw [RingHom.comp_assoc,retract,coord_cut]
  have h₂ : (ρ.comp ι).comp (restrictVars j) = π.comp (cut j).toRingHom := by
    rw [RingHom.comp_assoc,h₁]
    rfl
  have h₃ : σ.comp (restrictVars j) = barR.comp (cut j).toRingHom := by
    unfold σ
    rw [RingHom.comp_assoc,retract]
  have hh : ((G.map (restrictVars j)).map σ).eval 0 = 0 := by
    apply specialize_root ι (ci_inj hi hj) ρ σ (P := P.map (restrictVars j)) (t := t)
    · rwa [Polynomial.map_map,h₁]
    · rw [Polynomial.map_map,h₂]; exact ht
    · rwa [Polynomial.map_map,h₃,← Polynomial.map_map]
    · rw [Polynomial.map_map,h₃]; exact hz
    · rw [Polynomial.map_map,h₂]; exact he
  rw [Polynomial.map_map,h₃] at hh
  exact hh

end StanleyM3.HFT.Low
