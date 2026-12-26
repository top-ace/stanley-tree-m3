module
public import StanleyM3.Polygon.Tangent
public import StanleyM3.Disjoint.Polarize

/-! Polarization of the directional derivative. Vary one affine form
at a time and read the coefficient of its parameter. Only finitely
many parameters make the projection singular. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ} {A U W : Fin m → V} {F G : Form} {s t : List Form}
variable {D : Fin m → Fin m → V} {i j : Fin m} {d e : V}

open Polynomial
def vary (F G : Form) (z : ℚ) : Form :=
  ⟨F.dir+z • G.dir,F.offset+z*G.offset⟩

theorem Good.many (h : Good D F.dir) (G : Form) :
    {z : ℚ | Good D (vary F G z).dir}.Infinite := by
  let B := univ.image (fun ij : Fin m × Fin m =>
    -det F.dir (D ij.1 ij.2) / det G.dir (D ij.1 ij.2))
  refine Set.Infinite.mono ?_ (Set.infinite_univ.sdiff B.finite_toSet)
  intro z hz i j he
  simp only [vary,add_det,scale_det] at he
  have hn : det G.dir (D i j) ≠ 0 := by
    intro hh
    rw [hh,mul_zero,add_zero] at he
    exact h i j he
  exact hz.2 (mem_image.mpr ⟨(i,j),mem_univ _,(div_eq_iff hn).mpr
    (eq_neg_of_add_eq_zero_right he).symm⟩)

def mix (x u : V) (s : List Form) (F : Form) (n : ℕ) :=
  shift x x u s * val F x ^ n +
  out s x * (n:ℚ) * det F.dir u * val F x ^ (n-1)

def line (a b : ℚ) := C a + C b * X

theorem line_zero (a b : ℚ) (n : ℕ) : ((line a b)^n).coeff 0 = a^n := by
  simp [coeff_zero_eq_eval_zero,line]

theorem line_one (a b : ℚ) (n : ℕ) :
    ((line a b)^n).coeff 1 = (n:ℚ) * b * a^(n-1) := by
  cases n with
  | zero => simp [coeff_one]
  | succ n => exact Disjoint.linear_coeff a b n

theorem line_mul (a b : ℚ) (P : ℚ[X]) :
    (line a b * P).coeff 1 = a * P.coeff 1 + b * P.coeff 0 := by
  rw [line,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_mul]

def varyMix (x u : V) (s : List Form) (F G : Form) (n : ℕ) : ℚ[X] :=
  C (shift x x u s) * (line (val F x) (val G x))^(n+1) +
  C (out s x * ((n+1:ℕ):ℚ)) *
    (line (det F.dir u) (det G.dir u) * (line (val F x) (val G x))^n)

theorem varyMix_eval (x u : V) (s : List Form) (F G : Form) (n : ℕ) (z : ℚ) :
    (varyMix x u s F G n).eval z = mix x u s (vary F G z) (n+1) := by
  have he : val (vary F G z) x = val F x + val G x*z := by
    simp only [Disjoint.Plot.val,vary,add_det,scale_det]; ring
  rw [mix,he]
  simp only [varyMix,line,eval_add,eval_mul,eval_pow,eval_C,eval_X,
    vary,add_det,scale_det,Nat.add_sub_cancel]
  ring

theorem varyMix_one (x u : V) (s : List Form) (F G : Form) (n : ℕ) :
    (varyMix x u s F G n).coeff 1 = ((n+1:ℕ):ℚ) * mix x u (G::s) F n := by
  rw [varyMix,coeff_add,coeff_C_mul,coeff_C_mul,line_one,line_mul,line_one,line_zero,
    Nat.add_sub_cancel,mix,shift,out_cons]
  ring

theorem mixed (h : Filled A U) (d : V) (s : List Form)
    (hn : s.length+n < m) (hg : Good (slots A U) F.dir) :
    ∑ i, mix (A i) (tangent A U d i) s F n = 0 := by
  induction s generalizing F n with
  | nil =>
    cases n with
    | zero => simp [mix,shift]
    | succ n =>
      have hm := moments h d hg (n := n) (by simpa using hn)
      simp only [mix,shift,zero_mul,zero_add,out_nil,one_mul,Nat.add_sub_cancel,mul_assoc,
        ← mul_sum,hm,mul_zero]
  | cons G s ih =>
    let P := ∑ i, varyMix (A i) (tangent A U d i) s F G n
    have hp : P = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono _ (hg.many G)
      intro z hz
      change P.eval z = eval z 0
      rw [eval_zero]
      have hh : s.length+(n+1) < m := by rw [List.length_cons] at hn; omega
      simpa only [P,eval_finsetSum,varyMix_eval] using ih hh hz
    have he : P.coeff 1 = 0 := by rw [hp,coeff_zero]
    unfold P at he
    simp only [finsetSum_coeff,varyMix_one,← mul_sum] at he
    exact (mul_eq_zero.mp he).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

theorem tangent_jet (h : Filled A U) (hd : Good (slots A U) d) :
    Jet A A (tangent A U d) := by
  intro s hs
  have he := mixed h d s (n:=0) (F:=⟨d,0⟩) hs hd
  simpa [mix] using he

theorem rational_hull (h : Filled A U) :
    (m=4 ∨ m=6) ∧ ∃ σ π, Circular σ A π ∧ Indexed σ (slots A U) π π := by
  obtain ⟨d,hd⟩ := generic h.slot_ne
  have hf := normalized hd
  have g := h.config hf (tangent_jet h hd)
  obtain ⟨σ,π,ρ,hπ,_,hi⟩ := circles g
  refine ⟨σ.cardinal π,σ,π,hπ,fun i j k l => ?_⟩
  rw [← hf.pairs A]
  exact same_indexed g hi i j k l

end StanleyM3.Polygon
