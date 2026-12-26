module
public import StanleyM3.Disjoint.ResidueBlock

/-! Finite plane trajectories and their rational projections. The
cost variable is outermost, while an independent variable separates
plane directions in each coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
abbrev Path2 := ℚ[X] × ℚ[X]
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

def coord (x : Path2) (j : ℕ) : V := ((x.1).coeff j,(x.2).coeff j)
def ground (A : Fin m → Path2) (i : Fin m) := coord (A i) 0

def diff (A B : Fin m → Path2) (δ : Fin m → Fin m → ℕ) (i j : Fin m) :=
  coord (B j) (δ i j) - coord (A i) (δ i j)

def Near (n : ℕ) (x y : Path2) := ∀ i<n, coord x i = coord y i

structure Contact (n : ℕ) (x y : Path2) : Prop where
  low : Near n x y
  hit : coord x n ≠ coord y n

theorem Contact.zero (h : Contact n x₀ y₀) :
    n=0 ↔ coord x₀ 0 ≠ coord y₀ 0 := by
  constructor
  · rintro rfl;exact h.hit
  intro hh
  exact Nat.eq_zero_of_not_pos (fun hp => hh (h.low 0 hp))

theorem Near.pair (h : Near n x₀ y₀) : Close n x₀.1 y₀.1 ∧ Close n x₀.2 y₀.2 :=
  ⟨Close.of_coeff (fun i hi => congrArg Prod.fst (h i hi)),
    Close.of_coeff (fun i hi => congrArg Prod.snd (h i hi))⟩

theorem coord_add (x y : Path2) (i : ℕ) : coord (x+y) i = coord x i + coord y i := by
  simp [coord]

theorem coord_sub (x y : Path2) (i : ℕ) : coord (x-y) i = coord x i - coord y i := by
  simp [coord]

def proj (d u : V) : ℚ[X] := C (det d u)+C (dot d u)*X
def view (x d : V) (z : Path2) : Series :=
  C (proj d x) - C (proj d (1,0)) * z.1.map C - C (proj d (0,1)) * z.2.map C

theorem proj_sub (d u v : V) : proj d (u-v) = proj d u - proj d v := by
  rw [proj,proj,proj,det_sub,dot_sub,map_sub,map_sub];ring

theorem proj_neg (d u : V) : proj d (-u) = -proj d u := by
  rw [← zero_sub u,proj_sub];simp [proj]

theorem proj_split (d u : V) :
    proj d u = proj d (1,0)*C u.1 + proj d (0,1)*C u.2 := by
  simp [proj,det,dot]
  ring

theorem proj_ne (hd : d ≠ 0) (hv : v ≠ 0) : proj d v ≠ 0 := by
  intro hh
  have he := congrArg (eval 0) hh
  simp [proj] at he
  have he' := congrArg (eval 1) hh
  simp [proj,he] at he'
  exact dot_nonzero hd hv he he'

theorem proj_injective (hd : d ≠ 0) : Function.Injective (proj d) := by
  intro u v he
  by_contra hn
  exact proj_ne hd (sub_ne_zero.mpr hn) (by rw [proj_sub,he,sub_self])

theorem proj_zero (d : V) : proj d 0 = 0 := by simp [proj]

theorem view_zero (x d : V) (z : Path2) :
    (view x d z).coeff 0 = proj d (x-coord z 0) := by
  rw [view,coeff_sub,coeff_sub,coeff_C_zero,coeff_C_mul,coeff_C_mul,
    coeff_map,coeff_map,proj_sub,proj_split d (coord _ _),← sub_add_eq_sub_sub]
  rfl

theorem view_sub (x d : V) (u v : Path2) (n : ℕ) :
    (view x d u-view x d v).coeff n = proj d (coord v n - coord u n) := by
  rw [view,view,coeff_sub,coeff_sub,coeff_sub,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,coeff_C_mul,coeff_map,coeff_map,coeff_map,coeff_map,proj_sub,
    proj_split d (coord v n),proj_split d (coord u n)]
  simp only [coord];ring

theorem view_low (h : Near n x₀ y₀) (x d : V) :
    X^n ∣ view x d x₀ - view x d y₀ := by
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [view_sub,h _ hi,sub_self,proj_zero]

def axisEval (L : Series × Series × Series) (z : Path2) :=
  L.1 * (z.1.map C) + L.2.1 * (z.2.map C) + L.2.2

def Energy (N : ℕ) (A B : Fin m → Path2) :=
  ∀ L, SumClose N (axisEval L ∘ A) (axisEval L ∘ B)

theorem Energy.projection (h : Energy N A₀ B₀) (x d : V) :
    Positive N (view x d ∘ A₀) (view x d ∘ B₀) := by
  have he : view x d = axisEval (-C (proj d (1,0)),-C (proj d (0,1)),C (proj d x)) := by
    funext z
    simp only [view,axisEval];ring
  rw [he];exact (h _).positive

def prodForm (s : List Form) (z : Path2) :=
  (s.map (fun F => C F.dir.1 * z.2 - C F.dir.2 * z.1 + C F.offset)).prod

def Trials (N : ℕ) (A B : Fin m → Path2) :=
  ∀ s : List Form, s.length < m → Close N (∑ i, prodForm s (A i)) (∑ i, prodForm s (B i))

structure Frame (m : ℕ) (N l : ℕ) (A B : Fin m → Path2) (δ : Fin m → Fin m → ℕ) : Prop where
  size : 4 ≤ m
  wide : Wide (ground A) (ground B)
  hit : ∀ i j, Contact (δ i j) (A i) (B j)
  budget : l < N
  total : ∃ i, ∑ j, δ i j = l
  power : Energy N A B
  test : Trials N A B

end StanleyM3.Disjoint.Plot
