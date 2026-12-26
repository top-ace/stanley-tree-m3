module
public import StanleyM3.Polygon.Polar
public import StanleyM3.Polygon.Specialize

/-! ## A completed list of directions

Both the affine equivalence and the circular direction labels descend
to the original rational function field. Its set of variables can be
infinite. Only finitely many rational functions are specialized. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {K : Type} [Field K] {m : ℕ} {P T : Fin m → K × K}
variable {s : Shape} {π : Fin s.size ≃ Fin m}

theorem direction_iff {u v : K × K} (hu : u ≠ 0) (hv : v ≠ 0) :
    direction u = direction v ↔ area u v = 0 := by
  constructor
  · intro h
    change v ∈ direction u
    rw [h]
    change area v v = 0
    rw [area,mul_comm,sub_self]
  intro h
  obtain ⟨a,ha⟩ : ∃ a : K, v = a • u := by
    unfold area at h
    by_cases hn : u.1 = 0
    · have hn' : u.2 ≠ 0 := fun he => hu (Prod.ext hn he)
      refine ⟨v.2/u.2,Prod.ext ?_ ?_⟩ <;>
        simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
      linear_combination -h
    refine ⟨v.1/u.1,Prod.ext ?_ ?_⟩ <;>
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
    linear_combination h
  have hn : a ≠ 0 := fun he => hv (by rw [ha,he,zero_smul])
  ext z
  change area u z = 0 ↔ area v z = 0
  rw [ha,show area (a • u) z = a*area u z by
    simp only [area,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring,
    mul_eq_zero,or_iff_right hn]

/-- Circular indices in the original field. Each chord uses i+j and
the adjoined direction at i uses the missing index 2i. -/
def Numbered (s : Shape) (P T : Fin m → K × K) (π : Fin s.size ≃ Fin m) : Prop :=
  ∃ dir : Fin s.size → Set (K × K), Function.Injective dir ∧
    (∀ i j, i ≠ j → direction (P (π j)-P (π i)) = dir (i+j)) ∧
    (∀ i, direction (T (π i)) = dir (2 • i)) ∧
    (∀ i j, i ≠ j → direction (P (π j)-P (π i)) ≠ direction (T (π i)))

theorem numbered (h : Filled P T) (hi : Indexed s (slots P T) π π) :
    Numbered s P T π := by
  let dir (i : Fin s.size) := direction (slots P T (π 0) (π i))
  have hinj : Function.Injective dir := by
    intro i j he
    have hv := (direction_iff (h.slot_ne _ _) (h.slot_ne _ _)).mp he
    simpa only [zero_add] using (hi 0 i 0 j).mp hv
  have he (i j) : direction (slots P T (π i) (π j)) = dir (i+j) :=
    (direction_iff (h.slot_ne _ _) (h.slot_ne _ _)).mpr
      ((hi i j 0 (i+j)).mpr (zero_add _).symm)
  have hc (i j) (hne : i ≠ j) :
      direction (P (π j)-P (π i)) = dir (i+j) := by
    rw [← slots_off T (π.injective.ne hne),he]
  have ht (i) : direction (T (π i)) = dir (2 • i) := by
    rw [two_smul,← he,slots_self]
  refine ⟨dir,hinj,hc,ht,?_⟩
  intro i j hne
  rw [hc i j hne,ht,two_smul]
  exact hinj.ne (fun hj => hne (add_left_cancel hj).symm)

variable [CharZero K]

theorem hull_filled (σ : Type) [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K] (h : Filled P T) :
    (m=4 ∨ m=6) ∧ ∃ s : Shape, ∃ π, s.Affine P π ∧ Indexed s (slots P T) π π := by
  obtain ⟨x,hx⟩ := safe σ (supply P T)
  obtain ⟨A,U,ha,hu,hf⟩ := h.specialize hx
  obtain ⟨hm,s,π,hp,hi⟩ := rational_hull hf
  refine ⟨hm,s,π,affine_specializes ha hx (subset_union_right) hp.affine,?_⟩
  intro i j k l
  exact (hx.slots_iff ha hu _ _ _ _).trans (hi i j k l)

/-- A direction list, with the added directions supplied as nonzero
vectors T. The list equality retains all multiplicities. -/
theorem hull (σ : Type) [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K]
    (hm : 4 ≤ m) (hi : Function.Injective P) (hw : Spans P) (ht : ∀ i, T i ≠ 0)
    (he : ∀ i j, listAt P T i = listAt P T j) :
    (m=4 ∨ m=6) ∧ ∃ s : Shape, ∃ π : Fin s.size ≃ Fin m,
      s.Affine P π ∧ Numbered s P T π := by
  have hf := fill hm hi hw ht he
  obtain ⟨h,s,π,hp,hj⟩ := hull_filled σ hf
  exact ⟨h,s,π,hp,numbered hf hj⟩

end StanleyM3.Polygon
