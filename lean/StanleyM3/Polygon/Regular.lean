module
public import StanleyM3.Polygon.Hull
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Geometric interpretation of the rational chart. After extension
to a field containing a primitive root, the two coordinates are
independent linear combinations of its opposite frequencies. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m : ℕ} {s : Shape} {π : Fin s.size ≃ Fin m}
variable {K L : Type*} [Field K] [Field L] {ζ : L}
variable {P : Fin m → K × K}

def liftPair (φ : K →+* L) : K × K →+ L × L where
  toFun z := (φ z.1,φ z.2)
  map_zero' := by simp
  map_add' := by intros; simp

theorem lift_area (φ : K →+* L) (x y : K × K) :
    area (liftPair φ x) (liftPair φ y) = φ (area x y) := by simp [area,liftPair]

theorem Shape.Affine.map (h : s.Affine P π) (φ : K →+* L) :
    s.Affine (liftPair φ ∘ P) π := by
  obtain ⟨o,x,y,hd,he⟩ := h
  refine ⟨liftPair φ o,liftPair φ x,liftPair φ y,?_,fun i => ?_⟩
  · rw [lift_area]; simpa only [map_zero] using φ.injective.ne hd
  rw [Function.comp_apply,he,map_add,s.hom]

theorem half_power {n : ℕ} (hn : 0 < n) (h : IsPrimitiveRoot ζ (n*2)) :
    ζ^n = -1 := by
  have hh : (ζ^n)^2 = 1 := by rw [← pow_mul,h.pow_eq_one]
  exact (sq_eq_one_iff.mp hh).resolve_left (h.pow_ne_one_of_pos_of_lt hn.ne' (by omega))

theorem vertex_root (h : IsPrimitiveRoot ζ s.size) (i : Fin s.size) :
    s.vertex (1:L) ζ i = ζ^i.val := by
  cases s with
  | square =>
    have he := half_power (by decide : 0 < 2) h
    fin_cases i
    · exact (pow_zero ζ).symm
    · exact (pow_one ζ).symm
    · exact he.symm
    · change -ζ = ζ^3
      rw [pow_succ,he,neg_one_mul]
  | hexagon =>
    have he := half_power (by decide : 0 < 3) h
    have h₂ : ζ^2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hu : ζ+1 ≠ 0 := fun hz => h₂ (by rw [eq_neg_of_add_eq_zero_left hz]; simp)
    have hh : ζ^2 = ζ-1 := by
      apply mul_right_cancel₀ hu
      linear_combination he
    fin_cases i
    · exact (pow_zero ζ).symm
    · exact (pow_one ζ).symm
    · exact hh.symm
    · exact he.symm
    · change -ζ = ζ^4
      rw [pow_succ,he,neg_one_mul]
    · change 1-ζ = ζ^5
      rw [show 5=3+2 from rfl,pow_add,he,hh,neg_one_mul,neg_sub]

theorem root_gap (h : IsPrimitiveRoot ζ s.size) : ζ - ζ⁻¹ ≠ 0 := by
  have h₂ : ζ^2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by decide) (by cases s <;> decide)
  intro he
  exact h₂ (by rw [sq]; nth_rw 1 [sub_eq_zero.mp he]; exact inv_mul_cancel₀ (h.ne_zero (NeZero.ne _)))

theorem frequencies (h : IsPrimitiveRoot ζ s.size) (x y : L × L) (hd : area x y ≠ 0) :
    ∃ u v : L × L, area u v ≠ 0 ∧ x = u+v ∧ y = ζ • u + ζ⁻¹ • v := by
  let u := (ζ-ζ⁻¹)⁻¹ • (y-ζ⁻¹ • x)
  let v := x-u
  have hx : x=u+v := (add_sub_cancel u x).symm
  have hy : y=ζ • u + ζ⁻¹ • v := by
    have hh : (ζ-ζ⁻¹) • u = y-ζ⁻¹ • x := smul_inv_smul₀ (root_gap h) _
    rw [sub_smul] at hh
    rw [show v=x-u from rfl,smul_sub,← add_sub_assoc,add_sub_right_comm,hh,sub_add_cancel]
  refine ⟨u,v,?_,hx,hy⟩
  rw [hx,hy] at hd
  have hh : area (u+v) (ζ • u + ζ⁻¹ • v) = (ζ⁻¹-ζ)*area u v := by
    simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hh] at hd
  exact right_ne_zero_of_mul hd

theorem coordinate_roots (h : IsPrimitiveRoot ζ s.size) (i : Fin s.size) :
    s.vertex ((1,1) : L × L) (ζ,ζ⁻¹) i = (ζ^i.val,ζ⁻¹^i.val) := by
  apply Prod.ext
  · exact (s.hom (AddMonoidHom.fst L L) _ _ i).trans (vertex_root h i)
  exact (s.hom (AddMonoidHom.snd L L) _ _ i).trans (vertex_root h.inv i)

theorem Shape.Affine.regular (ha : s.Affine P π) (φ : K →+* L)
    (h : IsPrimitiveRoot ζ s.size) :
    ∃ o u v : L × L, area u v ≠ 0 ∧ ∀ i, liftPair φ (P (π i)) =
      o + (ζ^i.val • u + ζ⁻¹^i.val • v) := by
  obtain ⟨o,x,y,hd,he⟩ := ha.map φ
  obtain ⟨u,v,hv,hx,hy⟩ := frequencies h x y hd
  let f := (basis u v).toAddMonoidHom
  have hf : f (1,1) = x := by change (1:L) • u + (1:L) • v = x; rw [one_smul,one_smul,hx]
  have hg : f (ζ,ζ⁻¹) = y := hy.symm
  refine ⟨o,u,v,hv,fun i => ?_⟩
  have hu := s.hom f (1,1) (ζ,ζ⁻¹) i
  rw [coordinate_roots h,hf,hg] at hu
  exact (he i).trans (congrArg (o + ·) hu.symm)

end StanleyM3.Polygon
