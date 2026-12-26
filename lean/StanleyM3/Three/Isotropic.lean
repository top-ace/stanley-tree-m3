module
public import StanleyM3.Three.Tracks

/-! On the six slots, an isotropic three-space coincides with its own
orthogonal complement. The first vector need only be nonconstant. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Submodule Module
variable {α β γ : V} {W : Space} {U T Z : Seq}

def Nonconstant (α : V) := ∀ c : Fr, α ≠ c • (1:V)
def Isotropic (W : Space) := ∀ x ∈ W, ∀ y ∈ W, form Fr 3 x y = 0

structure Contains (W : Space) (α : V) (U T : Seq) (n : ℕ) : Prop where
  one : (1:V) ∈ W
  first : α ∈ W
  extra : T 0 ∈ W
  head : ∀ i < n, U i ∈ W

theorem plane_iso (ha : α ∈ perpendicular α) (hb : β ∈ perpendicular α)
    (hh : form Fr 3 β β = 0) : Isotropic (affinePlane α β) := by
  have h₁ := perp_base (mem_perpendicular.mp ha).1
  have hz (z : V) (hz : z ∈ affinePlane α β) :
      z ∈ perpendicular α ∧ form Fr 3 β z = 0 := by
    obtain ⟨x,y,w,rfl⟩ := plane_mem.mp hz
    refine ⟨add_mem (add_mem (Submodule.smul_mem _ _ hb)
      (Submodule.smul_mem _ _ ha)) (Submodule.smul_mem _ _ h₁),?_⟩
    rw [map_add,map_add,map_smul,map_smul,map_smul,hh,form_symm β α,
      (mem_perpendicular.mp hb).2,form_apply,mul_one,(mem_perpendicular.mp hb).1]
    simp
  intro x hx y hy
  obtain ⟨hp,hβ⟩ := hz y hy
  obtain ⟨r,s,t,rfl⟩ := plane_mem.mp hx
  rw [map_add,map_add,map_smul,map_smul,map_smul,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,hβ,
    (mem_perpendicular.mp hp).2,form_apply,one_mul,(mem_perpendicular.mp hp).1]
  simp

theorem full_plane (ha : Nonconstant α) (hb : β ∉ affineLine α)
    (hv : Isotropic (affinePlane α β)) :
    affinePlane α β = (form Fr 3).orthogonal (affinePlane α β) := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hx => hv _ hx _ hz
  have hn : α ∉ Fr ∙ (1:V) := fun h => by
    obtain ⟨c,hc⟩ := mem_span_singleton.mp h
    exact ha c hc.symm
  have hx : Fr ∙ (1:V) < affineLine α :=
    lt_of_le_not_ge (Submodule.span_mono (by simp)) (fun h => hn (h (index_line _)))
  have hy : affineLine α < affinePlane α β :=
    lt_of_le_not_ge (line_plane _ _) (fun h => hb (h (second_plane _ _)))
  have h₁ := Submodule.finrank_lt_finrank_of_lt hx
  have h₂ := Submodule.finrank_lt_finrank_of_lt hy
  rw [finrank_span_singleton (one_ne_zero : (1:V) ≠ 0)] at h₁
  have h₃ : 3 ≤ finrank Fr (affinePlane α β) := (Nat.succ_le_succ h₁).trans h₂
  rw [LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate _ _),vec_size]
  omega

theorem complete_plane (ha : Nonconstant α) (hb : β ∉ affineLine α)
    (hv : Isotropic (affinePlane α β)) (hp : γ ∈ perpendicular α)
    (he : form Fr 3 β γ = 0) : γ ∈ affinePlane α β := by
  rw [full_plane ha hb hv,LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  obtain ⟨r,s,t,rfl⟩ := plane_mem.mp hx
  rw [map_add,map_add,map_smul,map_smul,map_smul,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,he,
    (mem_perpendicular.mp hp).2,form_apply,one_mul,(mem_perpendicular.mp hp).1]
  simp

end StanleyM3.Three

