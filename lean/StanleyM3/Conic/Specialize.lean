module
public import StanleyM3.Many.ProjectionTest
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! Finite specialization.  No field homomorphism from Q(ξ) to Q
is assumed.  Each finite coefficient calculation commutes with
evaluation outside a finite set of poles. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Conic
open Finset Polynomial Many
open scoped Classical
variable {m n k p q r f N Δ : ℕ} {i j : Fin m}

abbrev K := RatFunc ℚ
abbrev O := PowerSeries K

open Filter
variable {a b : K} {A B : O} {F G : ℚ → T}

def read (t : ℚ) (a : K) := RatFunc.eval (RingHom.id ℚ) t a

theorem regular (a : K) : ∀ᶠ t : ℚ in cofinite, a.denom.eval₂ (RingHom.id ℚ) t ≠ 0 :=
  eventually_eval_ne_zero_cofinite a.denom_ne_zero

theorem read_zero (a : K) : ∀ᶠ t in cofinite, read t a=0 ↔ a=0 := by
  by_cases ha : a=0
  · simp [ha,read]
  filter_upwards [regular a,eventually_eval_ne_zero_cofinite (RatFunc.num_ne_zero ha)] with t ht hn
  exact iff_of_false (div_ne_zero hn ht) ha

theorem read_add (a b : K) :
    ∀ᶠ t in cofinite, read t (a+b)=read t a+read t b := by
  filter_upwards [regular a,regular b] with t ha hb
  exact RatFunc.eval_add _ _ ha hb

theorem read_mul (a b : K) :
    ∀ᶠ t in cofinite, read t (a*b)=read t a*read t b := by
  filter_upwards [regular a,regular b] with t ha hb
  exact RatFunc.eval_mul _ _ ha hb

theorem read_sum {ι : Type} (S : Finset ι) (g : ι → K) :
    ∀ᶠ t in cofinite, read t (∑ i ∈ S,g i)=∑ i ∈ S, read t (g i) := by
  induction S using Finset.induction_on with
  | empty => simp [read]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    filter_upwards [ih,read_add (g i) (∑ j ∈ S,g j)] with t ht hv
    rw [hv,ht]

/-- A family of rational polynomials realizes the first N coefficients
of a formal series after a generically valid specialization. -/
def Represents (N : ℕ) (A : O) (F : ℚ → T) :=
  ∀ r<N, ∀ᶠ t in cofinite, (F t).coeff r=read t (PowerSeries.coeff r A)

def jet (N : ℕ) (A : O) (t : ℚ) : T :=
  ∑ r ∈ range N,C (read t (PowerSeries.coeff r A))*X^r

theorem represents_jet (N : ℕ) (A : O) : Represents N A (jet N A) := by
  intro r hr
  refine Eventually.of_forall fun t => ?_
  rw [jet,finsetSum_coeff,sum_eq_single_of_mem r (mem_range.mpr hr)]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  exact fun j _ hj => by rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]

namespace Represents

theorem zero (N) : Represents N 0 (fun _ => 0) := by
  intro r _
  simp [read]

theorem one (N) : Represents N 1 (fun _ => 1) := by
  intro r _
  by_cases hr : r=0 <;> simp [hr,read,coeff_one,PowerSeries.coeff_one]

theorem add (ha : Represents N A F) (hb : Represents N B G) :
    Represents N (A+B) (fun t => F t+G t) := by
  intro r hr
  filter_upwards [ha r hr,hb r hr,read_add (PowerSeries.coeff r A) (PowerSeries.coeff r B)]
    with t h₁ h₂ h₃
  rw [coeff_add,map_add,h₁,h₂,h₃]

theorem neg (ha : Represents N A F) : Represents N (-A) (fun t => -F t) := by
  intro r hr
  filter_upwards [ha r hr,read_add (PowerSeries.coeff r A) (-PowerSeries.coeff r A)]
    with t h₁ h₂
  rw [coeff_neg,map_neg,h₁]
  rw [add_neg_cancel,show read t 0=0 from RatFunc.eval_zero ..] at h₂
  exact (neg_eq_of_add_eq_zero_right h₂.symm)

theorem sub (ha : Represents N A F) (hb : Represents N B G) :
    Represents N (A-B) (fun t => F t-G t) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem mul (ha : Represents N A F) (hb : Represents N B G) :
    Represents N (A*B) (fun t => F t*G t) := by
  intro r hr
  let g (p : ℕ × ℕ) := PowerSeries.coeff p.1 A*PowerSeries.coeff p.2 B
  have hh : ∀ᶠ t in cofinite, ∀ p ∈ antidiagonal r,
      (F t).coeff p.1*(G t).coeff p.2=read t (g p) := by
    apply (eventually_all_finset _).mpr
    intro p hp
    have he := mem_antidiagonal.mp hp
    filter_upwards [ha p.1 (by omega),hb p.2 (by omega),
      read_mul (PowerSeries.coeff p.1 A) (PowerSeries.coeff p.2 B)] with t h₁ h₂ h₃
    unfold g
    rw [h₁,h₂,h₃]
  filter_upwards [hh,read_sum (antidiagonal r) g] with t h₁ h₂
  rw [coeff_mul,PowerSeries.coeff_mul]
  exact (sum_congr rfl h₁).trans h₂.symm

theorem pow (ha : Represents N A F) (k : ℕ) :
    Represents N (A^k) (fun t => F t^k) := by
  induction k with
  | zero => simp only [pow_zero];exact one _
  | succ k ih => simpa only [pow_succ] using ih.mul ha

theorem sum {ι : Type} {S : Finset ι} {x : ι → O} {y : ι → ℚ → T}
    (h : ∀ i ∈ S,Represents N (x i) (y i)) :
    Represents N (∑ i ∈ S,x i) (fun t => ∑ i ∈ S,y i t) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact zero _
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem coeff (h : Represents N A F) (hr : r<N) :
    ∀ᶠ t in cofinite, (F t).coeff r=0 ↔ PowerSeries.coeff r A=0 := by
  filter_upwards [h r hr,read_zero (PowerSeries.coeff r A)] with t h₁ h₂
  rw [h₁,h₂]

theorem order (h : Represents N A F) (hr : r≤N) :
    ∀ᶠ t in cofinite, Van r (F t) ↔ PowerSeries.X^r ∣ A := by
  have hh : ∀ᶠ t in cofinite, ∀ j ∈ range r,(F t).coeff j=0 ↔ PowerSeries.coeff j A=0 :=
    (eventually_all_finset _).mpr fun _ hj => h.coeff ((mem_range.mp hj).trans_le hr)
  filter_upwards [hh] with t ht
  rw [Van,X_pow_dvd_iff,PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h j hj => (ht j (mem_range.mpr hj)).mp (h j hj),
    fun h j hj => (ht j (mem_range.mpr hj)).mpr (h j hj)⟩

end Represents
end StanleyM3.Conic
