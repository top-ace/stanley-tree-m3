module
public import StanleyM3.Obstruction.Probe
public import StanleyM3.Obstruction.Descent
public import StanleyM3.Moments.Divided

/-! Averaging the row and column equations forces the means of every
two-cut count above the last column to be affine in the labels. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (divided divided_erase divided_affine)
variable {g : Candidates} {d : ℕ → ℕ} {β : ℚ}

def mean (g : Candidates) (f : RTree → ℚ) (i : Fin g.m) : ℚ := (f (g.x i) + f (g.y i)) / 2
def affineMean (g : Candidates) (f : RTree → ℚ) : Prop :=
  ∃ a b : ℚ, ∀ i, mean g f i = a + b*g.b i

namespace Candidates.Run
variable (u : g.Run d)

def avg (i : Fin g.m) (t : ℕ) : R := sc (1/2) * (u.D false i t + u.D true i t)

def bar (_u : g.Run d) (i : Fin g.m) (t : ℕ) : R :=
  sc (1/2) * (row d t (g.x i) + row d t (g.y i))

theorem avg_diff (i : Fin g.m) (t : ℕ) :
    u.avg i t = ∑ j ∈ g.others i, sc ((g.b j-g.b i)⁻¹) * (u.bar j t - u.bar i t) := by
  rw [avg,D,D,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Candidates.branch,Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true,bar]
  ring

theorem avg_coeff (i : Fin g.m) (t : ℕ) (ν : Exp) :
    (u.avg i t).coeff ν =
      divided g.b (mean g fun x => (row d t x).coeff ν) i := by
  rw [u.avg_diff,MvPolynomial.coeff_sum,divided_erase]
  refine sum_congr rfl fun j _ => ?_
  simp only [mean,bar,MvPolynomial.coeff_C_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,div_eq_mul_inv]
  ring

theorem avg_pair (i : Fin g.m) {t v w : ℕ} (he : d v + d w = t) (hv : v ≠ g.a) :
    (u.avg i t).coeff (Finsupp.single v 1 + Finsupp.single w 1) =
    divided g.b (mean g (pairAt v w)) i := by
  rw [u.avg_coeff]
  congr 1
  funext j
  rw [mean,mean,row_coeff_pair d (g.left_size j) he hv,row_coeff_pair d (g.right_size j) he hv]

end Candidates.Run

theorem Candidates.probe_pair_cost (g : Candidates) {v w : ℕ} (hw : g.r ≤ w) (hv : w < v)
    (ha : v+w < g.a) : g.probeCost v + g.probeCost w = 6 ∨ g.probeCost v + g.probeCost w = 7 := by
  have := g.kr
  have := g.nk
  unfold Candidates.probeCost Candidates.price Candidates.z
  split_ifs <;> omega

theorem Aligned.aux_pair (h : Aligned g β) (v w : ℕ) (hw : g.r ≤ w) (hv : w < v)
    (ha : v+w < g.a) : affineMean g (pairAt v w) := by
  obtain ⟨u⟩ := g.run g.probe_free
  have hr := h.probe u
  have ht := g.probe_pair_cost hw hv ha
  have he (i : Fin g.m) := u.avg_pair i (w := w) (v := v) rfl (by omega)
  apply divided_affine g.b_inj (c := divided g.b (mean g (pairAt v w)) g.first)
  intro i
  rw [← he,← he,Candidates.Run.avg,Candidates.Run.avg,hr.probe_const h.ne false false i g.first ht,
    hr.probe_const h.ne true true i g.first ht]

theorem Aligned.rule (h : Aligned g β) : Rule g (affineMean g) := by
  refine ⟨?_,?_,?_,?_,?_,?_,h.aux_pair⟩
  · rintro f h ⟨a,b,he⟩ hh
    refine ⟨a,b,fun i => ?_⟩
    rw [← he,mean,mean,hh _ (g.left i),hh _ (g.right i)]
  · intro c
    exact ⟨c,0,fun i => by simp [mean]⟩
  · obtain ⟨a,ha⟩ := h.shared
    refine ⟨a,β,fun i => ?_⟩
    change (g.leftLast i + g.rightLast i)/2 = _
    rw [(ha i).1,(ha i).2]
    ring
  · rintro f h ⟨a,b,he⟩ ⟨c,d,hf⟩
    refine ⟨a+c,b+d,fun i => ?_⟩
    unfold mean at *
    linear_combination he i + hf i
  · rintro f h ⟨a,b,he⟩ ⟨c,d,hf⟩
    refine ⟨a-c,b-d,fun i => ?_⟩
    unfold mean at *
    linear_combination he i - hf i
  rintro c f ⟨a,b,he⟩
  refine ⟨c*a,c*b,fun i => ?_⟩
  unfold mean at *
  linear_combination c * he i

/-- The square term is forced by the equal last counts. -/
theorem Aligned.square (h : Aligned g β) :
    ∃ a b, ∀ i, mean g (pairAt g.r g.r) i = a + b*g.b i + β^2/2 * (g.b i)^2 := by
  obtain ⟨a,b,he⟩ := h.rule.diagonal
  obtain ⟨c,hc⟩ := h.shared
  refine ⟨(a+c^2)/2,b/2+c*β,fun i => ?_⟩
  specialize he i
  change ((2 * pairAt _ _ (g.x i) - (g.leftLast i)^2) +
    (2 * pairAt _ _ (g.y i) - (g.rightLast i)^2))/2 = _ at he
  rw [(hc i).1,(hc i).2] at he
  unfold mean
  linear_combination he/2

end StanleyM3.Obstruction
