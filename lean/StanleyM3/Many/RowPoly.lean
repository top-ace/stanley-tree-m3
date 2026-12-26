module
public import StanleyM3.Many.Quadratic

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

def factor (x y z : Fin m → T) (a b : T) (i j : Fin m) :=
  a*(x i-x j) + b*(y i-z j)

def row (x y z : Fin m → T) (a b : T) (i : Fin m) :=
  ∏ j, factor x y z a b i j

def fan (s : Fin m → Fin m → ℚ) (a b : ℚ) (i : Fin m) :=
  ∏ j ∈ univ.erase i, (a+b*s i j)

theorem row_eq (x y z : Fin m → T) (a b : T) (i : Fin m) :
    row x y z a b i = -(gap x y z a b).eval (line x y a b i) := by
  rw [gap,eval_sub,rootsPoly_at,zero_sub,neg_neg,eval_rootsPoly,row]
  exact prod_congr rfl fun j _ => by unfold factor line;ring

theorem row_cross (x y z : Fin m → T) (a b : T) (i : Fin m) :
    row x y z a b i * (∏ j ∈ univ.erase i,(x i-x j)) =
      den x (delta y z) i * (b * ∏ j ∈ univ.erase i, factor x y z a b i j) := by
  rw [row,← mul_prod_erase _ _ (mem_univ i),den,delta,
    show factor x y z a b i i = b*(y i-z i) by simp [factor]]
  ring

variable (q : Grid x y z ρ f n)
include q

theorem Grid.factor (a b : T) (h : i ≠ j) :
    Term (ρ i j) (Many.factor x y z a b i j)
      ((a.coeff 0+b.coeff 0*slope x y z ρ i j)*(x i-x j).coeff (ρ i j)) := by
  have hh := ((Term.zero a).mul (q.atX h).term).add ((Term.zero b).mul (q.regular h))
  rw [zero_add] at hh
  rw [add_mul,mul_assoc (b.coeff 0)]
  exact hh

theorem Grid.row_equal (a b : T) (i j : Fin m) :
    Van (f+n) (row x y z a b i - row x y z a b j) := by
  rw [row_eq,row_eq,neg_sub_neg]
  exact q.stable ..

theorem Grid.row_lead (a b : T) (i : Fin m) :
    Term f (row x y z a b i) (lead x y z f * (b.coeff 0 *
      fan (slope x y z ρ) (a.coeff 0) (b.coeff 0) i)) := by
  have hl : Van f (row x y z a b i) := by rw [row_eq];exact (q.low ..).opp
  have hx := Term.prod (S:=univ.erase i) (k:=ρ i) (f:=fun j => x i-x j)
    (b:=fun j => (x i-x j).coeff (ρ i j)) (fun _ hj => (q.atX (mem_erase.mp hj).1.symm).term)
  have hs := Term.prod (S:=univ.erase i) (k:=ρ i) (f:=Many.factor x y z a b i)
    (b:=fun j => (a.coeff 0+b.coeff 0*slope x y z ρ i j)*(x i-x j).coeff (ρ i j))
    (fun _ hj => q.factor a b (mem_erase.mp hj).1.symm)
  rw [prod_mul_distrib] at hs
  have hv := (Term.zero b).mul hs
  rw [zero_add] at hv
  have hh := (hl.term.mul hx).coeff
  rw [row_cross,((q.den i).mul hv).coeff] at hh
  refine ⟨hl,?_⟩
  apply mul_right_cancel₀ (show ∏ j ∈ univ.erase i,(x i-x j).coeff (ρ i j) ≠ 0 from
    prod_ne_zero_iff.mpr (fun _ hj => q.neX (mem_erase.mp hj).1.symm))
  rw [← hh,fan];ring


theorem Grid.shift (h : i ≠ j) (l : Fin m) :
    ∃ t, l ≠ t ∧ slope x y z ρ l t = slope x y z ρ i j := by
  let a : T := C (-slope x y z ρ i j)
  have hv := (q.row_equal a 1 i l).same (show f<f+n by have := q.pos;omega)
  rw [(q.row_lead _ _ _).coeff,(q.row_lead _ _ _).coeff] at hv
  have hh := mul_left_cancel₀ q.initial hv
  simp only [a,coeff_C_zero,show (1:T).coeff 0=1 by simp,fan,one_mul] at hh
  rw [prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ _⟩) (neg_add_cancel _)] at hh
  obtain ⟨t,ht,he⟩ := prod_eq_zero_iff.mp hh.symm
  exact ⟨t,(mem_erase.mp ht).1.symm,by linarith⟩

omit q in
theorem Rigid.chords (p : Rigid x y z ρ f n) (hy : ∃ i, value y i ≠ 0) :
    Chords (value x) (value y) (slope x y z ρ) (rate x y z f) (offset x y z f) :=
  ⟨p.size,hy,fun h => p.shift h,p.antisymm,fun h => p.first h,fun h => p.second h⟩

end StanleyM3.Many
