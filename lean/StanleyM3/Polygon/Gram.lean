module
public import StanleyM3.Polygon.Orbit

/-! The invariant form classifies the orbit without computing angles.
For three distinct directions the Gram determinant leaves only
the equilateral configuration. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m} {a b c t : ℚ}
variable {L M N : V →ₗ[ℚ] V}

theorem three_vectors (x y z : V) :
    det y z • x + det z x • y + det x y • z = 0 := by
  ext <;> simp [det] <;> ring

theorem gram_zero {p q r : ℚ} (hr : r ≠ 0)
    (h₁ : 2*p+t*q+a*r = 0) (h₂ : t*p+2*q+b*r = 0) (h₃ : a*p+b*q+2*r = 0) :
    4-t^2-a^2-b^2+t*a*b = 0 := by
  apply mul_right_cancel₀ hr
  linear_combination (t*b-2*a)/2*h₁ + (t*a-2*b)/2*h₂ + (4-t^2)/2*h₃

theorem gram_step (x y z u : V) {R p q r : ℚ} (hn : R ≠ 0)
    (hx : 2*bil A B u x = p*R)
    (hy : 2*bil A B u y = q*R)
    (hz : 2*bil A B u z = r*R) :
    p*det y z+q*det z x+r*det x y=0 := by
  have he := congrArg (bil A B u) (three_vectors x y z)
  have h₀ : bil A B u 0=0 := by simp [bil]
  rw [bil_add,bil_add,bil_scale,bil_scale,bil_scale,h₀] at he
  apply mul_right_cancel₀ hn
  linear_combination 2*he - det y z*hx - det z x*hy - det x y*hz

namespace Orbit
variable (g : Orbit A B)
include g

theorem gram (h : det (A i) (A j) ≠ 0)
    (ht : 2*bil A B (A i) (A j) = t*bil A B (A i) (A i))
    (ha : 2*bil A B (A i) (A k) = a*bil A B (A i) (A i))
    (hb : 2*bil A B (A j) (A k) = b*bil A B (A i) (A i)) :
    4-t^2-a^2-b^2+t*a*b=0 := by
  have hn := (bil_pos g.wide (g.nz i)).ne'
  apply gram_zero h
  · exact gram_step _ _ _ _ hn rfl ht ha
  · exact gram_step _ _ _ _ hn (by rw [bil_symm];exact ht) (by rw [g.radii j i]) hb
  exact gram_step _ _ _ (A k) hn (by rw [bil_symm];exact ha) (by rw [bil_symm];exact hb)
    (by rw [g.radii k i])

theorem alternatives (h : A j ≠ A i) (h' : A j ≠ -A i) :
    ∃ a : ℚ, (a = -1 ∨ a = 0 ∨ a = 1) ∧
      2*bil A B (A i) (A j) = a*bil A B (A i) (A i) := by
  rcases g.pair i j h h' with hh|hh|hh
  · exact ⟨-1,.inl rfl,by rw [hh,neg_one_mul]⟩
  · exact ⟨0,.inr (.inl rfl),by rw [hh,zero_mul]⟩
  exact ⟨1,.inr (.inr rfl),by rw [hh,one_mul]⟩

theorem third_direction (h : det (A i) (A j) ≠ 0)
    (ht : 2*bil A B (A i) (A j) = t*bil A B (A i) (A i)) (hv : t = 0 ∨ t = 1)
    (hk : A k ≠ A i) (hk' : A k ≠ -A i)
    (hl : A k ≠ A j) (hl' : A k ≠ -A j) :
    t = 1 ∧ (A k = A i - A j ∨ A k = A j - A i) := by
  obtain ⟨a,ha,ea⟩ := g.alternatives hk hk'
  obtain ⟨b,hb,eb⟩ := g.alternatives hl hl'
  rw [g.radii j i] at eb
  have hh := g.gram h ht ea eb
  have hc : t=1 ∧ (a=1 ∨ b=1) := by
    rcases hv with rfl|rfl <;> rcases ha with rfl|rfl|rfl <;>
      rcases hb with rfl|rfl|rfl <;> norm_num at hh <;> norm_num
  obtain ⟨rfl,hc⟩ := hc
  refine ⟨rfl,?_⟩
  have hp := (bil_pos g.wide (g.nz i)).ne'
  rcases hc with rfl|rfl
  · left
    have hu := g.same_trace (show bil A B (A i) (A k) = bil A B (A i) (A j) by linarith) hl
    rw [ea,one_mul] at hu
    exact eq_sub_of_add_eq (smul_right_injective _ hp hu.symm)
  right
  have hu := g.same_trace (show bil A B (A j) (A k) = bil A B (A j) (A i) by
    rw [bil_symm _ _ (A j) (A i)];linarith) hk
  rw [eb,one_mul,g.radii j i] at hu
  exact eq_sub_of_add_eq (smul_right_injective _ hp hu.symm)

end Orbit

/-- Initial oriented pair and the symmetry carrying one to the other. -/
structure Arc (A B : Fin m → V) (x y : V) (t : ℚ) (L : V →ₗ[ℚ] V) : Prop
    extends Orbit A B where
  start : ∃ i, A i = x
  apart : det x y ≠ 0
  angle : t = 0 ∨ t = 1
  symm : Motion A B L
  first : L x = y
  trace : tr L = t

theorem initial_pair (g : Orbit A B) :
    ∃ i j : Fin m, A j ≠ A i ∧ A j ≠ -A i := by
  let i : Fin m := ⟨0,by have := g.size; omega⟩
  obtain ⟨k,hk⟩ := g.anti i
  obtain ⟨j,hj,hj'⟩ := third g.size i k
  exact ⟨i,j,g.inj.ne hj,g.inj.ne hj' ∘ (·.trans hk.symm)⟩

theorem oriented (g : Orbit A B) :
    ∃ i j : Fin m, ∃ t : ℚ, A j ≠ A i ∧ A j ≠ -A i ∧ (t=0 ∨ t=1) ∧
      2*bil A B (A i) (A j) = t * bil A B (A i) (A i) := by
  obtain ⟨i,j,h,h'⟩ := initial_pair g
  obtain ⟨t,hv,ht⟩ := g.alternatives h h'
  rcases hv with rfl|hv
  · obtain ⟨k,hk⟩ := g.anti j
    refine ⟨i,k,1,?_,?_,.inr rfl,?_⟩
    · rw [hk]; exact fun e => h' (neg_eq_iff_eq_neg.mp e)
    · rw [hk,ne_eq,neg_inj]; exact h
    rw [hk,bil_opp]
    linear_combination -ht
  exact ⟨i,j,t,h,h',hv,ht⟩

theorem arc (g : Orbit A B) : ∃ x y t L, Arc A B x y t L := by
  obtain ⟨i,j,t,h,h',hv,ht⟩ := oriented g
  obtain ⟨L,hL,he⟩ := g.move i j
  refine ⟨A i,A j,t,L,g,⟨i,rfl⟩,g.apart h h',hv,hL,he,?_⟩
  have ha := hL.pair (A i)
  rw [he,ht] at ha
  exact mul_right_cancel₀ (bil_pos g.wide (g.nz i)).ne' ha.symm

namespace Arc
variable (f : Arc A B x y t L)
include f

theorem next : L y = t • y - x := by
  have he := trace_eq f.symm.area x
  rw [f.first,f.trace] at he
  exact eq_sub_of_add_eq he

theorem all (k : Fin m) :
    A k = x ∨ A k = y ∨ A k = -x ∨ A k = -y ∨
      (t = 1 ∧ (A k = x-y ∨ A k = y-x)) := by
  by_cases h₁ : A k=x
  · exact .inl h₁
  by_cases h₂ : A k=y
  · exact .inr (.inl h₂)
  by_cases h₃ : A k= -x
  · exact .inr (.inr (.inl h₃))
  by_cases h₄ : A k= -y
  · exact .inr (.inr (.inr (.inl h₄)))
  refine .inr (.inr (.inr (.inr ?_)))
  obtain ⟨i,rfl⟩ := f.start
  obtain ⟨j,hj⟩ := f.symm.first.at_point i
  rw [f.first] at hj
  subst y
  refine f.third_direction f.apart ?_ f.angle h₁ h₃ h₂ h₄
  have ht := f.symm.pair (A i)
  rwa [f.first,f.trace] at ht

end Arc

end StanleyM3.Polygon
