module
public import StanleyM3.Disjoint.Conic

/-! A chord direction determines an affine reflection of the conic.
Centering at the common barycenter gives a determinant-minus-one
linear transformation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}

namespace Pencil
variable (P : Pencil)

def top (d : V) : ℚ :=
  det P.F.dir d * det P.G.dir d - P.q * (det P.H.dir d * det P.J.dir d)

def mid (x d : V) : ℚ := P.dif x x d

theorem second (x d : V) (c : ℚ) : P.dif x (x+c • d) d = P.mid x d + c * P.top d := by
  simp only [mid,dif,shift,out_cons,out_nil,val_add,top];ring

theorem mid_smul (x d : V) (c : ℚ) : P.mid x (c • d) = c * P.mid x d := by
  simp only [mid,dif,shift,det_scale];ring

theorem top_smul (d : V) (c : ℚ) : P.top (c • d) = c^2 * P.top d := by
  simp only [top,det_scale];ring

theorem change (x d : V) (c : ℚ) :
    P.eval (x+c • d) = P.eval x + c * P.dif x (x+c • d) d := by
  rw [eval,eval,shift_gap (a:=c) (x:=x) (u:=d) rfl,shift_gap (a:=c) (x:=x) (u:=d) rfl,dif]
  ring

theorem right (h : P.on x y u) (he : y=x+c • u) : P.eval y=0 := by
  rw [he,P.change,← he,h.1,h.2,mul_zero,zero_add]

def reflect (d x : V) := x + (-(P.mid x d / P.top d)) • d

theorem reflect_eq (ht : P.top d ≠ 0) (he : y=x+c • d)
    (hd : P.dif x y d = 0) : P.reflect d x = y := by
  rw [he,P.second] at hd
  rw [reflect,he,show -(P.mid x d / P.top d) = c by field_simp;linear_combination -hd]

theorem reflect_same (x d : V) (hc : c ≠ 0) : P.reflect (c • d) x = P.reflect d x := by
  rw [reflect,reflect,P.mid_smul,P.top_smul,smul_smul]
  by_cases ht : P.top d = 0
  · simp [ht]
  rw [show - (c * P.mid x d / (c^2 * P.top d))*c = -(P.mid x d/P.top d) by field_simp]

def step (d : V) : V →ₗ[ℚ] ℚ where
  toFun x := -(P.mid x d-P.mid 0 d)/P.top d
  map_add' := by
    intro x y
    simp only [mid,dif,shift,out_cons,out_nil,val,det_add,det_zero];ring
  map_smul' := by
    intro a x
    simp only [mid,dif,shift,out_cons,out_nil,val,det_scale,det_zero,
      RingHom.id_apply,smul_eq_mul];ring

theorem step_dir (hd : P.top d ≠ 0) : P.step d d = -2 := by
  change -(P.mid d d-P.mid 0 d)/P.top d = _
  have h : P.mid d d-P.mid 0 d = 2 * P.top d := by
    simp only [mid,dif,shift,out_cons,out_nil,val,det_zero,top];ring
  rw [h];field_simp

def turn (d : V) : V →ₗ[ℚ] V := LinearMap.id + (P.step d).smulRight d

theorem turn_apply (d x : V) : P.turn d x = x+(P.step d x) • d := rfl

theorem affine (d x : V) : P.reflect d x = P.turn d x + P.reflect d 0 := by
  rw [reflect,turn_apply,reflect,zero_add,add_assoc,← add_smul]
  rw [show P.step d x + -(P.mid 0 d / P.top d) = -(P.mid x d / P.top d) by
    change -(P.mid x d-P.mid 0 d)/P.top d + _ = _
    ring]

theorem turn_invol (hd : P.top d ≠ 0) : Function.Involutive (P.turn d) := by
  intro x
  rw [turn_apply,turn_apply,map_add,map_smul,smul_eq_mul,P.step_dir hd,add_assoc,
    ← add_smul,show P.step d x + (P.step d x + P.step d x * -2) = 0 by ring,zero_smul,add_zero]

theorem turn_det (hd : P.top d ≠ 0) (x y : V) : det (P.turn d x) (P.turn d y) = -det x y := by
  have h : det d y • x + det x d • y = det x y • d := by
    ext <;> simp [det] <;> ring
  have he := congrArg (P.step d) h
  rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,P.step_dir hd] at he
  simp only [turn_apply,det_add,add_det,det_scale,scale_det,det_self]
  linear_combination he

end Pencil

def center (A : Fin m → V) := (m:ℚ)⁻¹ • ∑ i, A i
def normed (A : Fin m → V) (i : Fin m) := A i - center A

structure Reflection (A B : Fin m → V) (d : V) (L : V →ₗ[ℚ] V) : Prop where
  det_neg : ∀ x y, det (L x) (L y) = -det x y
  invol : Function.Involutive L
  to_other : ∀ i, ∃ j, L (normed A i) = normed B j
  from_other : ∀ j, ∃ i, L (normed B j) = normed A i
  dir : ∀ i j, det d (B j-A i) = 0 → A i ≠ B j → L (normed A i) = normed B j

namespace Config
variable (g : Config A B D a)
include g

theorem pencil (i j : Fin m) : ∃ P : Pencil, P.top (D i j) ≠ 0 ∧
    ∀ k, P.on (A k) (B k) (D k k) := by
  by_cases he : i = j
  · subst j
    obtain ⟨j,hj,_⟩ := third g.size i i
    obtain ⟨q,hq,hp⟩ := g.conic hj.symm
    refine ⟨_,?_,hp⟩
    simpa only [Pencil.top,design,axis,line,det_self,zero_mul,zero_sub,neg_ne_zero]
      using mul_ne_zero hq (mul_ne_zero (g.clean i j i hj) (g.col i j i hj))
  obtain ⟨q,_,hp⟩ := g.conic he
  refine ⟨_,?_,hp⟩
  simpa only [Pencil.top,design,axis,line,det_self,zero_mul,mul_zero,sub_zero]
    using mul_ne_zero (g.clean i i j he) (g.col j j i (Ne.symm he))

theorem reflects {P : Pencil} (hp : ∀ k, P.on (A k) (B k) (D k k))
    (ht : P.top d ≠ 0) (hd : d ≠ 0) (he : det d (D i j) = 0) :
    P.reflect d (A i) = B j := by
  obtain ⟨c,hc,hv⟩ := parallel_nonzero hd (g.nz i j) he
  rw [← P.reflect_same (A i) d hc,← hv]
  have hn : P.top (D i j) ≠ 0 := by rw [hv,P.top_smul]; exact mul_ne_zero (pow_ne_zero _ hc) ht
  by_cases hij : i=j
  · subst j
    exact P.reflect_eq hn (g.gap i) (hp i).2
  have hm : B j=A i+(1:ℚ) • D i j := by rw [one_smul,g.node i j (g.off _ _ hij)];abel
  apply P.reflect_eq hn hm
  have h := P.right (hp j) (g.gap j)
  rw [hm,P.change,← hm,(hp i).1,zero_add,one_mul] at h
  exact h

theorem matching (hd : d ≠ 0) (hc : incidence d D) :
    ∃ p : Equiv.Perm (Fin m), ∀ i, det d (D i (p i)) = 0 := by
  obtain ⟨i,j,h⟩ := hc
  choose p hp using fun k => count_exists (F := D k) (d := d)
    (by rw [g.rows d hd k i];exact count_pos h)
  have hi : Function.Injective p := by
    intro u v he
    by_contra huv
    have hx := hp u
    rw [he] at hx
    exact g.col _ _ _ huv (trans hd hx (hp v))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),hp⟩

theorem centers : center A = center B := by
  rw [center,center,g.moments.sum_eq (by have := g.size; omega) g.gap]

theorem mirror (i j : Fin m) : ∃ L, Reflection A B (D i j) L ∧
    ∀ k l, det (D i j) (D k l) = 0 → L (normed A k) = normed B l := by
  let d := D i j
  have hd := g.nz i j
  obtain ⟨P,ht,hp⟩ := g.pencil i j
  obtain ⟨p,hp'⟩ := g.matching hd ⟨i,j,det_self _⟩
  have hh : P.turn d (center A) + P.reflect d 0 = center B := by
    have he (k) := g.reflects hp ht hd (hp' k)
    have hu := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun k _ =>
      (P.affine d _).symm.trans (he k))
    simp only [Finset.sum_add_distrib,← map_sum,sum_const,card_univ,Fintype.card_fin] at hu
    rw [Equiv.sum_comp p B] at hu
    rw [center,center,map_smul,← hu,smul_add,← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by have := g.size; omega : m ≠ 0))]
  have hv (k l) (he : det d (D k l)=0) :
      P.turn d (normed A k) = normed B l := by
    rw [normed,normed,map_sub,← hh,← g.reflects hp ht hd he,P.affine,add_sub_add_right_eq_sub]
  refine ⟨P.turn d,⟨P.turn_det ht,P.turn_invol ht,fun k => ⟨p k,hv _ _ (hp' k)⟩,
    ?_,?_⟩,hv⟩
  · intro l
    obtain ⟨k,rfl⟩ := p.surjective l
    exact ⟨k,by rw [← hv _ _ (hp' _),P.turn_invol ht]⟩
  intro k l h he
  exact hv _ _ (by rw [g.node _ _ he]; exact h)
end Config

end StanleyM3.Disjoint.Plot
