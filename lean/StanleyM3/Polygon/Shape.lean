module
public import StanleyM3.Polygon.Gram
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Rational normal forms of the two regular polygons. The coordinates
are given in the basis of the first two radius vectors. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ} {K : Type*} [Field K]
variable {x y u v : V} {L : V →ₗ[ℚ] V}

inductive Shape where
  | square
  | hexagon

def area (x y : K × K) := x.1*y.2 - x.2*y.1

namespace Shape

def size : Shape → ℕ
  | square => 4
  | hexagon => 6

instance (s : Shape) : NeZero s.size := by cases s <;> constructor <;> decide

def half : (s : Shape) → Fin s.size
  | square => 2
  | hexagon => 3

theorem neg_half (s : Shape) : -s.half = s.half := by cases s <;> decide

theorem half_val (s : Shape) : s.half.val = s.size / 2 := by cases s <;> rfl

def angle : Shape → ℚ
  | square => 0
  | hexagon => 1

/-- In this basis a quarter turn has matrix [[0,-1],[1,0]]
and a sixth turn has matrix [[0,-1],[1,1]]. -/
def vertex {G : Type*} [AddCommGroup G] : (s : Shape) → G → G → Fin s.size → G
  | square, x, y => ![x,y,-x,-y]
  | hexagon, x, y => ![x,y,y-x,-x,-y,x-y]

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] (s : Shape)

@[simp] theorem vertex_zero (x y : G) : s.vertex x y 0 = x := by cases s <;> rfl

@[simp] theorem vertex_one (x y : G) : s.vertex x y 1 = y := by cases s <;> rfl

theorem opposite (x y : G) (i : Fin s.size) :
    s.vertex x y (i+s.half) = -s.vertex x y i := by
  cases s with
  | square =>
    fin_cases i
    · rfl
    · rfl
    · exact (neg_neg x).symm
    · exact (neg_neg y).symm
  | hexagon =>
    fin_cases i
    · rfl
    · rfl
    · exact (neg_sub y x).symm
    · exact (neg_neg x).symm
    · exact (neg_neg y).symm
    · exact (neg_sub x y).symm

def previous {H : Type*} [AddCommGroup H] (s : Shape) (x y : H) :=
  match s with
  | square => -y
  | hexagon => x-y

theorem backward (x y : G) (i : Fin s.size) :
    s.vertex x (s.previous x y) i = s.vertex x y (-i) := by
  cases s with
  | square =>
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact neg_neg y
  | hexagon =>
    fin_cases i
    · rfl
    · rfl
    · exact sub_sub_cancel_left x y
    · rfl
    · exact neg_sub x y
    · exact sub_sub_cancel x y

theorem hom (f : G →+ H) (x y : G) (i : Fin s.size) :
    f (s.vertex x y i) = s.vertex (f x) (f y) i := by
  cases s with
  | square =>
    fin_cases i
    · rfl
    · rfl
    · exact map_neg f x
    · exact map_neg f y
  | hexagon =>
    fin_cases i
    · rfl
    · rfl
    · exact map_sub f y x
    · exact map_neg f x
    · exact map_neg f y
    · exact map_sub f x y

theorem rotate (h : L x = y) (h' : L y = s.angle • y - x) (i : Fin s.size) :
    L (s.vertex x y i) = s.vertex x y (i+1) := by
  cases s with
  | square =>
    rw [angle,zero_smul,zero_sub] at h'
    fin_cases i
    · exact h
    · exact h'
    · change L (-x) = -y; rw [map_neg,h]
    · change L (-y) = x; rw [map_neg,h',neg_neg]
  | hexagon =>
    rw [angle,one_smul] at h'
    fin_cases i
    · exact h
    · exact h'
    · change L (y-x) = -x; rw [map_sub,h',h]; abel
    · change L (-x) = -y; rw [map_neg,h]
    · change L (-y) = x-y; rw [map_neg,h',neg_sub]
    · change L (x-y) = x; rw [map_sub,h',h]; abel

def canonical (s : Shape) : Fin s.size → ℤ × ℤ := s.vertex (1,0) (0,1)

theorem canonical_inj : Function.Injective s.canonical := by
  cases s <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem expand (x y : V) (i : Fin s.size) :
    s.vertex x y i = ((s.canonical i).1:ℚ) • x + ((s.canonical i).2:ℚ) • y := by
  let f : (ℤ × ℤ) →+ V :=
    { toFun := fun z => (z.1:ℚ) • x+(z.2:ℚ) • y
      map_zero' := by simp
      map_add' := by intros; simp [add_smul]; abel }
  have hx : f (1,0) = x := by simp [f]
  have hy : f (0,1) = y := by simp [f]
  exact ((s.hom f (1,0) (0,1) i).trans (by rw [hx,hy])).symm

theorem injective (h : det x y ≠ 0) : Function.Injective (s.vertex x y) := by
  intro i j he
  rw [s.expand x y i,s.expand x y j] at he
  have h₁ := congrArg (det x) he
  have h₂ := congrArg (fun z => det z y) he
  simp only [det_add,det_scale,add_det,scale_det,det_self,mul_zero,zero_add,add_zero] at h₁ h₂
  exact s.canonical_inj (Prod.ext (Int.cast_injective (mul_right_cancel₀ h h₂))
    (Int.cast_injective (mul_right_cancel₀ h h₁)))

/-- An invertible affine image of a square or a regular hexagon,
with an explicit circular numbering. -/
def Affine (P : Fin m → K × K) (e : Fin s.size ≃ Fin m) : Prop :=
  ∃ o x y, area x y ≠ 0 ∧ ∀ i, P (e i) = o + s.vertex x y i

theorem cardinal (e : Fin s.size ≃ Fin m) : m = 4 ∨ m = 6 := by
  have he := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_fin] at he
  cases s <;> simp [size] at he <;> omega

end Shape

end StanleyM3.Polygon
