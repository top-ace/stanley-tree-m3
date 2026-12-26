module
public import StanleyM3.Disjoint.Antipode

/-! The size restriction in the direction argument. A centered set
acted on transitively by rational rotations, with its antipodes,
must be a parallelogram or an affine regular hexagon. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
variable {L M N : V →ₗ[ℚ] V}

structure Orbit (A B : Fin m → V) : Prop where
  size : 4 ≤ m
  wide : Wide A B
  inj : Function.Injective A
  nz : ∀ i, A i ≠ 0
  anti : ∀ i, ∃ j, A j = -A i
  move : ∀ i j, ∃ L, Motion A B L ∧ L (A i)=A j

theorem ofConfig (g : Config A B D a) : Orbit (normed A) (normed B) := by
  refine ⟨g.size,wide_norm g,normed_inj g.left_injective,g.center_free,g.opposite.1,?_⟩
  intro i j
  obtain ⟨L,hL,hL'⟩ := g.mirror i i
  obtain ⟨M,hM,hM'⟩ := g.mirror j i
  exact ⟨_,compose g.left_injective g.right_injective hM hL,by
    rw [LinearMap.comp_apply,hL' _ _ (det_self _),← hM' _ _ (det_self _),hM.invol]⟩

theorem bil_sub (A B : Fin m → V) (x y z : V) :
    bil A B x (y-z) = bil A B x y - bil A B x z := by
  rw [eq_sub_iff_add_eq,← bil_add,sub_add_cancel]

theorem bil_opp (A B : Fin m → V) (x y : V) :
    bil A B x (-y) = -bil A B x y := by
  simp [bil,sum_neg_distrib];ring

theorem perpendicular_basis (h : Wide A B) (hd : det x y ≠ 0)
    (hx : bil A B x z=0) (hy : bil A B y z=0) : z=0 := by
  by_contra hz
  exact hd (perpendicular h hz ((bil_symm ..).trans hx) ((bil_symm ..).trans hy))

namespace Orbit
variable (g : Orbit A B)
include g

theorem radii (i j : Fin m) : bil A B (A i) (A i) = bil A B (A j) (A j) := by
  obtain ⟨L,hL,he⟩ := g.move i j
  rw [← he,hL.bil_eq]

theorem pair (i j : Fin m) (hn : A j ≠ A i) (hp : A j ≠ -A i) :
    2*bil A B (A i) (A j) = -bil A B (A i) (A i) ∨
    2*bil A B (A i) (A j) = 0 ∨
    2*bil A B (A i) (A j) = bil A B (A i) (A i) := by
  obtain ⟨L,hL,he⟩ := g.move i j
  obtain ⟨z,hz⟩ := orbit_integer hL.first (g.nz i) hL.area
  obtain ⟨hl,hr⟩ := hL.range g.wide (g.nz i)
  have hn' : -2 ≤ z ∧ z ≤ 2 := by rw [← hz] at hl hr;exact_mod_cast And.intro hl hr
  have h₁ : z ≠ -2 := by
    rintro rfl; exact hp (he.symm.trans (hL.half g.wide (by simpa using hz.symm) _))
  have h₂ : z ≠ 2 := by
    rintro rfl; exact hn (he.symm.trans (hL.fixed g.wide (by simpa using hz.symm) _))
  rw [← he,hL.pair,← hz]
  rcases (show z= -1 ∨ z=0 ∨ z=1 by omega) with rfl|rfl|rfl <;> simp

theorem same_trace (h : bil A B (A i) (A j) = bil A B (A i) (A k)) (he : A j ≠ A k) :
    (2*bil A B (A i) (A j)) • A i =
      bil A B (A i) (A i) • (A j + A k) := by
  obtain ⟨L,hL,hl⟩ := g.move i j
  obtain ⟨M,hM,hm⟩ := g.move i k
  have hn := (bil_pos g.wide (g.nz i)).ne'
  have ht : tr L = tr M := by
    apply mul_right_cancel₀ hn
    rw [← hL.pair,← hM.pair,hl,hm,h]
  have hu := orbit_pair g.wide (g.nz i) hL hM ht (by rwa [hl,hm])
  rw [hl,hm] at hu
  rw [hu,← hl,hL.pair,smul_smul,mul_comm]

theorem apart (h : A j ≠ A i) (he : A j ≠ -A i) : det (A i) (A j) ≠ 0 := by
  intro hv
  obtain ⟨c,hc⟩ := parallel (g.nz i) hv
  have hh := g.radii i j
  rw [hc,bil_scale,bil_symm _ _ (c • _) _,bil_scale] at hh
  have hm : c^2=1 := by
    apply mul_right_cancel₀ (bil_pos g.wide (g.nz i)).ne'
    rwa [one_mul,pow_two,mul_assoc,eq_comm]
  rcases sq_eq_one_iff.mp hm with rfl|rfl
  · exact h (by rw [hc,one_smul])
  exact he (by rw [hc,neg_one_smul])

end Orbit
end StanleyM3.Polygon
