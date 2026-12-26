module
public import StanleyM3.Many.Weighted

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {p q : T}

/-- Data after clearing the branch denominators, before choosing the
second direction modulo the first. -/
structure Wide (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (d e u : ℕ) : Prop where
  size : 4 ≤ m
  positive : 0<u
  width : u<d
  short : e≤u
  pair : ∀ i j, i≠j → ρ i j=ρ j i
  within : ∀ i j, i≠j → u≤ρ i j ∧ ρ i j<d
  attained : ∃ i j, i≠j ∧ ρ i j=u
  xx : ∀ i j, i≠j → Van (ρ i j) (x i-x j)
  sharp : ∀ i j, i≠j → (x i-x j).coeff (ρ i j) ≠ 0
  test : RangeTest x y z u (m*(d-u)+u)
  active : ∃ i k t, k≤e ∧ Term k (y i-z i) t ∧ t≠0

def rotate (p q : T) (c : ℕ) (x y : Fin m → T) (i : Fin m) :=
  X^c*(p*y i-q*x i)

def fits (p q : T) (c u : ℕ) (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) :=
  ∀ i j, i ≠ j → Van (ρ i j+u) (rotate p q c x y i-rotate p q c x z j)

structure Pivot (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (d e u c : ℕ) (p q : T) : Prop
    extends Wide x y z ρ d e u where
  close : Van u p
  unit : p.coeff u ≠ 0
  high : c<d
  adjusted : fits p q c u x y z ρ
  least : ∀ b, fits p q b u x y z ρ → c≤b
  fixed : ∃ i j, i≠j ∧ rotate p q c x y i-rotate p q c x z j=0

theorem Wide.pivot (w : Wide x y z ρ d e u) : ∃ p q c, Pivot x y z ρ d e u c p q := by
  obtain ⟨i,j,h,he⟩ := w.attained
  let p := x i-x j
  let q := y i-z j
  have hp := w.xx i j h
  have ht := w.sharp i j h
  rw [he] at hp ht
  have hv : fits p q (d-1) u x y z ρ := by
    intro l t hl
    have hh := (hp.right (y l-z t)).sub
      (((w.xx l t hl).down (w.within _ _ hl).1).left q)
    rw [rotate,rotate,← mul_sub,show p*y l-q*x l-(p*z t-q*x t)=
      p*(y l-z t)-q*(x l-x t) by ring]
    exact (hh.scale (d-1)).down (by have := (w.within _ _ hl).2;omega)
  have H : ∃ c,fits p q c u x y z ρ := ⟨_,hv⟩
  refine ⟨p,q,Nat.find H,w,hp,ht,?_,Nat.find_spec H,fun b h => Nat.find_min' H h,
    i,j,h,?_⟩
  · have := Nat.find_min' H hv
    have := w.width
    omega
  unfold rotate p q;ring

end StanleyM3.Many
