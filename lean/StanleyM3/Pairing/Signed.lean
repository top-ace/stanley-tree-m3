module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import StanleyM3.Moments.Nodal

/-! Two lists with opposite signs. Coordinates are indexed by positions,
so two repeated entries still give distinct axes of the pairing. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

abbrev Slot (m : ℕ) := Fin m ⊕ Fin m
abbrev Vec (K : Type) (m : ℕ) := Slot m → K
variable {u v x y : Vec K m}

def contrast (K : Type) [Field K] (m : ℕ) : Vec K m →ₗ[K] K where
  toFun f := (∑ i, f (.inl i)) - ∑ i, f (.inr i)
  map_add' f g := by simp only [Pi.add_apply,Finset.sum_add_distrib]; ring
  map_smul' c f := by simp [Finset.mul_sum,mul_sub]

def form (K : Type) [Field K] (m : ℕ) : LinearMap.BilinForm K (Vec K m) :=
  LinearMap.mk₂ K (fun u v => contrast K m (u*v))
    (by intros; rw [add_mul,map_add]) (by intros; rw [smul_mul_assoc,map_smul])
    (by intros; rw [mul_add,map_add]) (by intros; rw [mul_smul_comm,map_smul])

theorem form_apply (x y : Vec K m) : form K m x y = contrast K m (x*y) := rfl

theorem form_symm (x y : Vec K m) : form K m x y = form K m y x := by
  rw [form_apply,form_apply,mul_comm]

theorem form_left (x : Vec K m) (i : Fin m) :
    form K m x (Pi.single (Sum.inl i) 1) = x (.inl i) := by
  rw [form_apply]
  simp [contrast,Pi.single_apply]

theorem form_right (x : Vec K m) (i : Fin m) :
    form K m x (Pi.single (Sum.inr i) 1) = -x (.inr i) := by
  rw [form_apply]
  simp [contrast,Pi.single_apply]

theorem form_nondegenerate (K : Type) [Field K] (m : ℕ) : (form K m).Nondegenerate := by
  have h (x : Vec K m) (hx : ∀ y, form K m x y = 0) : x = 0 := by
    funext i
    cases i with
    | inl i => exact (form_left x i).symm.trans (hx _)
    | inr i => exact neg_eq_zero.mp ((form_right x i).symm.trans (hx _))
  exact ⟨h,fun y hy => h y (fun x => (form_symm y x).trans (hy x))⟩

theorem contrast_one (K : Type) [Field K] (m : ℕ) : contrast K m 1 = 0 := by
  simp [contrast]

def affineLine (x : Vec K m) := span K ({x,1} : Set (Vec K m))
def affinePlane (x y : Vec K m) := span K ({y,x,1} : Set (Vec K m))

theorem line_mem : u ∈ affineLine x ↔ ∃ a b : K, a • x+b • (1:Vec K m) = u :=
  mem_span_pair

theorem plane_mem : u ∈ affinePlane x y ↔
    ∃ a b c : K, a • y+b • x+c • (1:Vec K m) = u := mem_span_triple

theorem base_line (x : Vec K m) : (1 : Vec K m) ∈ affineLine x :=
  subset_span (by simp)

theorem index_line (x : Vec K m) : x ∈ affineLine x := subset_span (by simp)

theorem line_plane (x y : Vec K m) : affineLine x ≤ affinePlane x y :=
  span_mono (by simp)

theorem base_plane (x y : Vec K m) : (1 : Vec K m) ∈ affinePlane x y :=
  line_plane _ _ (base_line _)

theorem first_plane (x y : Vec K m) : x ∈ affinePlane x y := line_plane _ _ (index_line _)
theorem second_plane (x y : Vec K m) : y ∈ affinePlane x y := subset_span (by simp)

def Apart (x : Vec K m) : Prop := ∀ i j, x (.inl i) ≠ x (.inr j)

theorem line_size (hm : 0 < m) (ha : Apart x) : 2 ≤ finrank K (affineLine x) := by
  let i : Fin m := ⟨0,hm⟩
  have ho : (1 : Vec K m) ≠ 0 := fun e =>
    one_ne_zero (show (1:K) = 0 from congrFun e (Sum.inl i))
  have hn : x ∉ span K ({(1:Vec K m)} : Set (Vec K m)) := by
    intro h
    obtain ⟨a,he⟩ := mem_span_singleton.mp h
    apply ha i i
    rw [← he]
    simp
  have hl : (K ∙ (1:Vec K m)) < affineLine x :=
    lt_of_le_not_ge (span_mono (by simp)) (fun h => hn (h (index_line x)))
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  rwa [finrank_span_singleton ho] at hd

theorem plane_size (hm : 0 < m) (ha : Apart x) (hn : y ∉ affineLine x) :
    3 ≤ finrank K (affinePlane x y) := by
  have he : affineLine x < affinePlane x y :=
    lt_of_le_not_ge (line_plane x y) (fun h => hn (h (second_plane x y)))
  exact lt_of_le_of_lt (line_size hm ha) (Submodule.finrank_lt_finrank_of_lt he)

theorem vec_size (K : Type) [Field K] (m : ℕ) : finrank K (Vec K m) = m+m := by
  simp [Vec,Slot]

end StanleyM3.Pairing

