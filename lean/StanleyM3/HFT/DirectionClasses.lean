module
public import StanleyM3.HFT.PureExtension
public import StanleyM3.HFT.DirectionBounds
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
@[expose] public section
open IntermediateField Polynomial Module
noncomputable section
namespace StanleyM3.HFT
open Galois
variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosure K L]
  {M D k p j r q : ℕ} [NeZero M] {ζ a : L}

theorem adjacent_degree (h : Direction M D k p j) (hζ : IsPrimitiveRoot ζ M)
    (hc : Irreducible (cyclotomic M K)) {x y : L} (hxy : y/x = ζ)
    (hx : (minpoly K x).natDegree < D) (hy : (minpoly K y).natDegree < D) : False := by
  have he (z : L) := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) z)
  let E := K⟮x⟯ ⊔ K⟮y⟯
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) y)
  have hz : K⟮ζ⟯ ≤ E := by
    rw [adjoin_simple_le_iff,← hxy]
    exact E.div_mem ((show K⟮y⟯ ≤ E from le_sup_right) (mem_adjoin_simple_self K y))
      ((show K⟮x⟯ ≤ E from le_sup_left) (mem_adjoin_simple_self K x))
  rw [← he x] at hx
  rw [← he y] at hy
  apply h.no_small_pair hx hy (Module.finrank_pos (R := K) (M := E))
    (finrank_sup_le _ _) _ (finrank_dvd_of_le_right le_sup_left) (finrank_dvd_of_le_right le_sup_right)
  have hd := finrank_dvd_of_le_right hz
  rwa [he,← hζ.minpoly_eq_cyclotomic_of_irreducible hc,natDegree_cyclotomic] at hd

theorem two_classes (h : Direction M D k p j) (hζ : IsPrimitiveRoot ζ M) (ha : a ≠ 0)
    (hc : Irreducible (cyclotomic M K))
    (hu : ∀ i : ZMod M, (minpoly K (val a ζ i)).natDegree ≤ D) :
    ∃ i j : ZMod M, (minpoly K (val a ζ i)).natDegree = D ∧
      (minpoly K (val a ζ j)).natDegree = D ∧ minpoly K (val a ζ i) ≠ minpoly K (val a ζ j) := by
  classical
  by_contra! bad
  let s := Finset.univ.filter fun i : ZMod M => (minpoly K (val a ζ i)).natDegree = D
  have hs : ∀ i, i ∈ s ↔ (minpoly K (val a ζ i)).natDegree = D := by simp [s]
  have hl : s.card ≤ D := by
    rcases s.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    have hi' := (hs _).mp hi
    have hsub : Set.MapsTo (val a ζ) (s : Set (ZMod M)) (images K (val a ζ i)) := by
      intro j hj
      rw [images_eq,mem_rootSet,bad i j hi' ((hs j).mp hj)]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),minpoly.aeval _ _⟩
    have hc' := Nat.card_le_card_of_injective (Set.MapsTo.restrict _ _ _ hsub)
      (fun _ _ e => Subtype.ext (val_inj hζ ha (congrArg Subtype.val e)))
    change Nat.card ↥s ≤ Nat.card (images K (val a ζ i)) at hc'
    simpa only [images_card,hi',Nat.card_eq_fintype_card,Fintype.card_coe] using hc'
  have hh : 2*D < M := by
    rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide
  obtain ⟨i,hi,hj⟩ := adjacent_outside (Equiv.addRight 1) s (by rw [ZMod.card]; omega)
  have hd (t : ZMod M) (ht : t ∉ s) : (minpoly K (val a ζ t)).natDegree < D :=
    lt_of_le_of_ne (hu t) (mt (hs _).mpr ht)
  apply adjacent_degree K h hζ hc _ (hd _ hi) (hd _ hj)
  change val a ζ (i + 1) / val a ζ i = ζ
  rw [Galois.val,Galois.val,div_eq_iff (mul_ne_zero ha (pow_ne_zero _ (hζ.ne_zero (NeZero.ne M))))]
  have he : ζ ^ (i+1).val = ζ ^ (i.val+1) := by
    rw [← ZMod.natCast_zmod_val i,← Nat.cast_one (R := ZMod M),← Nat.cast_add,
      ZMod.val_natCast,ZMod.natCast_zmod_val]
    exact (congrArg (fun d => ζ ^ ((i.val+1)%d)) hζ.eq_orderOf).trans (pow_mod_orderOf _ _)
  rw [he,pow_succ]; ring


/-- Arithmetic and field-theoretic conclusions from the direction-degree
bound. The bound itself comes from the leading-weight relation. -/
theorem direction_classes (σ : Type)
    [Algebra (MvPolynomial σ ℚ) K] [IsFractionRing (MvPolynomial σ ℚ) K]
    (hp : 0 < p) (hq : 0 < q) (hj : 2*j < r) (hk : k*j < r)
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p))
    (hζ : IsPrimitiveRoot ζ M) (ha : a ≠ 0)
    (hu : ∀ i : ZMod M, (minpoly K (val a ζ i)).natDegree ≤ D) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j ∧
    ∃ i j : ZMod M, (minpoly K (val a ζ i)).natDegree = D ∧
      (minpoly K (val a ζ j)).natDegree = D ∧ minpoly K (val a ζ i) ≠ minpoly K (val a ζ j) := by
  obtain ⟨i,h⟩ := orbits σ K hζ ha
  have hh := h.trans (Nat.mul_le_mul_left _ (hu i))
  have hb : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D := by
    unfold Affine.loss at hh
    split at hh
    · exact Or.inr ⟨by assumption,hh⟩
    · exact Or.inl (by simpa using hh)
  obtain ⟨hq',hr,hd⟩ := directions hp hq hj hk hM hD hb
  exact ⟨hq',hr,hd,two_classes K hd hζ ha (cyclotomic_pure σ K (NeZero.pos M)) hu⟩

end StanleyM3.HFT
