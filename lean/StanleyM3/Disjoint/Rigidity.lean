module
public import StanleyM3.Disjoint.Align

/-! At order λ the ordinary signed moments of test products become
first-difference equations on each paired slot, including λ = 0. -/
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
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

def readForm (F : Form) (z : Path2) : ℚ[X] :=
  C F.dir.1 * z.2 - C F.dir.2 * z.1 + C F.offset

theorem read_zero (F : Form) (z : Path2) :
    (readForm F z).coeff 0 = val F (coord z 0) := by
  rw [readForm,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_zero];rfl

theorem read_sub (F : Form) (x y : Path2) (l : ℕ) :
    (readForm F y - readForm F x).coeff l = det F.dir (coord y l-coord x l) := by
  rw [readForm,readForm,add_sub_add_right_eq_sub,coeff_sub,coeff_sub,coeff_sub,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,det_sub]
  simp only [det,coord]

theorem prod_cons (F : Form) (s : List Form) (z : Path2) :
    prodForm (F::s) z = readForm F z * prodForm s z := rfl

theorem prod_zero (s : List Form) (z : Path2) :
    (prodForm s z).coeff 0 = out s (coord z 0) := by
  induction s with
  | nil => simp [prodForm]
  | cons F s ih => rw [prod_cons,Obstruction.mul_0,read_zero,ih,out_cons]

theorem read_close (h : Near l x₀ y₀) (F : Form) : Close l (readForm F y₀) (readForm F x₀) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [read_sub,h j hj,sub_self,det_zero]

theorem prod_close (h : Near l x₀ y₀) (s : List Form) :
    Close l (prodForm s y₀) (prodForm s x₀) := by
  induction s with
  | nil => simp [Close,prodForm]
  | cons F s ih => exact (read_close h F).mul ih

theorem prod_shift (h : Near l x₀ y₀) (s : List Form) :
    (prodForm s y₀ - prodForm s x₀).coeff l =
      shift (coord x₀ 0) (coord y₀ 0) (coord y₀ l - coord x₀ l) s := by
  induction s with
  | nil => simp [prodForm,shift]
  | cons F s ih =>
    rw [prod_cons,prod_cons,show readForm F y₀ * prodForm s y₀ - readForm F x₀ * prodForm s x₀ =
      (readForm F y₀-readForm F x₀) * prodForm s y₀ +
        readForm F x₀ * (prodForm s y₀-prodForm s x₀) by ring,
      coeff_add,edge _ _ (read_close h F),left_edge _ _ (prod_close h s),read_sub,
      prod_zero,read_zero,ih,shift]

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem jet (hd : ∀ i, δ i i = l) :
    Jet (ground A₀) (ground B₀) (fun i => diff A₀ B₀ δ i i) := by
  intro s hs
  have hh := (g.test s hs).symm.coeff g.budget
  rw [← sub_eq_zero,← coeff_sub,← Finset.sum_sub_distrib,finsetSum_coeff] at hh
  refine (sum_congr rfl (g := fun i => (prodForm s (B₀ i)-prodForm s (A₀ i)).coeff l)
    ?_).trans hh
  intro i _
  dsimp only
  rw [diff,hd,prod_shift (show Near l (A₀ i) (B₀ i) by
    rw [← hd i];exact (g.hit i i).low)];rfl

theorem rigid : ∃ (p : Equiv.Perm (Fin m)) (c : ℚ),
    Config (ground A₀) (ground (B₀ ∘ p)) (diff A₀ (B₀ ∘ p) (fun i j => δ i (p j))) c := by
  rcases l.eq_zero_or_pos with hl|hl
  · have hs := g.separate hl
    have hj := g.jet (g.diagonal fun i j _ => hs i j)
    have hg (i) : ground B₀ i = ground A₀ i + (1:ℚ) • diff A₀ B₀ δ i i := by
      rw [g.deck.node i i (hs _ _),one_smul,add_sub_cancel]
    exact ⟨1,1,g.deck,g.deck.separated_clean hs hj hg,hg,fun i j _ => hs i j,hj⟩
  obtain ⟨p,hp⟩ := g.align hl
  obtain ⟨_,hc,ho⟩ := (g.perm p).matched hp
  refine ⟨p,0,(g.perm p).deck,hc,?_,ho,(g.perm p).jet ((g.perm p).diagonal ho)⟩
  intro i; rw [hp,zero_smul,add_zero]

end Frame
end StanleyM3.Disjoint.Plot
