module
public import StanleyM3.Polygon.Circle

/-! A finite set of tests for the circular order. Doubled radii avoid
dividing by a possibly specialized coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m : ℕ} {s : Shape} {π : Fin s.size ≃ Fin m}
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {K : Type*} [Field K]

def origin₂ (P : Fin m → G) (π : Fin s.size ≃ Fin m) :=
  P (π 0) + P (π s.half)

def radius₂ (P : Fin m → G) (π : Fin s.size ≃ Fin m) (i : Fin s.size) :=
  P (π i) + P (π i) - origin₂ P π

def error (P : Fin m → G) (π : Fin s.size ≃ Fin m) (i : Fin s.size) :=
  radius₂ P π i - s.vertex (radius₂ P π 0) (radius₂ P π 1) i

def testsFor (P : Fin m → G) (s : Shape) : Finset G :=
  univ.image fun t : (Fin s.size ≃ Fin m) × Fin s.size => error P t.1 t.2

def testsAll (P : Fin m → G) : Finset G := testsFor P .square ∪ testsFor P .hexagon

theorem test_mem (P : Fin m → G) (π : Fin s.size ≃ Fin m) (i : Fin s.size) :
    error P π i ∈ testsAll P := by
  have hv : error P π i ∈ testsFor P s := mem_image.mpr ⟨(π,i),mem_univ _,rfl⟩
  cases s
  · exact mem_union_left _ hv
  exact mem_union_right _ hv

theorem radius_hom (f : G →+ H) (P : Fin m → G) (π : Fin s.size ≃ Fin m) (i : Fin s.size) :
    f (radius₂ P π i) = radius₂ (f ∘ P) π i := by
  simp only [radius₂,origin₂,map_sub,map_add,Function.comp_apply]

theorem error_hom (f : G →+ H) (P : Fin m → G) (π : Fin s.size ≃ Fin m) (i : Fin s.size) :
    f (error P π i) = error (f ∘ P) π i := by
  rw [error,map_sub,radius_hom,s.hom,radius_hom,radius_hom,error]

theorem area_scale (u v : K × K) (a b : K) :
    area (a • u) (b • v) = a*b*area u v := by
  simp only [area,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem radius_affine {P : Fin m → K × K} {x y o : K × K}
    (h : ∀ i, P (π i) = o+s.vertex x y i) (i : Fin s.size) :
    radius₂ P π i = (2:K) • s.vertex x y i := by
  have hh := s.opposite x y 0
  rw [zero_add,s.vertex_zero] at hh
  rw [radius₂,origin₂,h,h,h,s.vertex_zero,hh,two_smul]
  abel

theorem test_eq {P : Fin m → K × K} (h : s.Affine P π) :
    ∀ i, error P π i = 0 := by
  obtain ⟨o,x,y,_,he⟩ := h
  intro i
  rw [error,sub_eq_zero,radius_affine he,radius_affine he,radius_affine he,
    s.vertex_zero,s.vertex_one]
  exact s.hom (DistribSMul.toAddMonoidHom (K × K) (2:K)) x y i

theorem test_area {P : Fin m → K × K} [NeZero (2:K)] (h : s.Affine P π) :
    area (radius₂ P π 0) (radius₂ P π 1) ≠ 0 := by
  obtain ⟨o,x,y,hd,he⟩ := h
  rw [radius_affine he,radius_affine he,s.vertex_zero,s.vertex_one,area_scale]
  exact mul_ne_zero (mul_ne_zero (NeZero.ne _) (NeZero.ne _)) hd

theorem affine_of_tests {P : Fin m → K × K} [NeZero (2:K)]
    (he : ∀ i, error P π i = 0) (hd : area (radius₂ P π 0) (radius₂ P π 1) ≠ 0) :
    s.Affine P π := by
  have hn := NeZero.ne (2:K)
  let f := DistribSMul.toAddMonoidHom (K × K) (2:K)⁻¹
  refine ⟨f (origin₂ P π),f (radius₂ P π 0),f (radius₂ P π 1),?_,?_⟩
  · rw [show ∀ z, f z = (2:K)⁻¹ • z from fun _ => rfl,show ∀ z, f z = (2:K)⁻¹ • z from fun _ => rfl,
      area_scale]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hn) (inv_ne_zero hn)) hd
  intro i
  rw [← s.hom f,← sub_eq_zero.mp (he i),← map_add,radius₂,add_sub_cancel,
    ← two_smul K]
  exact (inv_smul_smul₀ hn _).symm

/-- Linear part of the affine map in the basis of two radii. -/
def basis (x y : K × K) : (K × K) →ₗ[K] (K × K) where
  toFun z := z.1 • x + z.2 • y
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_add,smul_smul]

theorem basis_bijective {x y : K × K} (hd : area x y ≠ 0) :
    Function.Bijective (basis x y) := by
  let inv (z : K × K) := (area z y/area x y, area x z/area x y)
  have hl : Function.LeftInverse inv (basis x y) := by
    intro z
    ext <;> simp only [inv,basis,LinearMap.coe_mk,AddHom.coe_mk,area,Prod.fst_add,
      Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    all_goals rw [div_eq_iff (show x.1*y.2-x.2*y.1 ≠ 0 from hd)]; ring
  have hr : Function.RightInverse inv (basis x y) := by
    intro z
    unfold area at hd
    ext <;> simp only [inv,basis,LinearMap.coe_mk,AddHom.coe_mk,area,Prod.fst_add,
      Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd] <;> ring
  exact ⟨hl.injective,hr.surjective⟩

theorem Shape.Affine.equivalence {P : Fin m → K × K} (h : s.Affine P π) :
    ∃ (o : K × K) (L : (K × K) ≃ₗ[K] (K × K)),
      ∀ i, P (π i) = o + L (s.vertex (1,0) (0,1) i) := by
  obtain ⟨o,x,y,hd,he⟩ := h
  let L := LinearEquiv.ofBijective (basis x y) (basis_bijective hd)
  have hx : L (1,0) = x := by
    change (1:K) • x + (0:K) • y = _; simp
  have hy : L (0,1) = y := by
    change (0:K) • x + (1:K) • y = _; simp
  refine ⟨o,L,fun i => ?_⟩
  have hu : L (s.vertex (1,0) (0,1) i) = s.vertex (L (1,0)) (L (0,1)) i :=
    s.hom L.toLinearMap.toAddMonoidHom _ _ i
  rw [hu,hx,hy,he]

end StanleyM3.Polygon
