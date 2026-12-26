module
public import StanleyM3.Disjoint.Recover

/-! Recovery of an affine column from the diagonal convolution.
Only finitely many input slopes are used. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open HFT.High (barR)
variable {a m s c k d r i j n e : ℕ} {l h u v : Multiset RTree}
variable {x y w z : RTree} {F G : Series}
namespace Conv

variable {ι : Type} {A L : RTree → Series} {S : Finset ι} {B : ι → RTree → Series}
variable {t : Multiset RTree} {D : ℕ → RTree → Series}

theorem generated_sum (s : Finset ℕ) (h : ∀ i ∈ s, Generated t A S B (D i)) :
    Generated t A S B (fun x => ∑ i ∈ s, D i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Generated.const (t := t) (A := A) (S := S) (B := B) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

def comb (p : List RTree) (D : ℕ → RTree → Series) (n : ℕ) (x : RTree) :=
  ∑ i ∈ range (n+1), PowerSeries.coeff (n-i) (recover p) * D i x

theorem comb_generated (p : List RTree) (h : ∀ i ≤ n, Generated t A S B (D i)) :
    Generated t A S B (comb p D n) :=
  generated_sum (D := fun i x => PowerSeries.coeff (n-i) (recover p) * D i x)
    _ fun i hi => Generated.scale _ (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem comb_difference (p : List RTree) {G : Rows} {x y : RTree}
    (hh : ∀ i ≤ n, D i x - D i y = PowerSeries.coeff i (kernel p * tail k F) +
        (L x - L y) * PowerSeries.coeff i G) :
    comb p D n x - comb p D n y =
      PowerSeries.coeff n (totals * tail k F) +
        PowerSeries.coeff n (recover p * G) * (L x-L y) := by
  rw [comb,comb,← sum_sub_distrib,← recover_mul p,mul_assoc,mul_comm (recover p) _,
    mul_comm (recover p) G,PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sub,hh i (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

theorem affine (p : List RTree) {G : Rows} (hz : ∃ z, z ∈ t) (he : 0 < e)
    (hg : Binary e G) (hu : PowerSeries.coeff 0 G = 1)
    (hd : ∀ i < e, Generated t A S B (D i))
    (hc : ∀ x ∈ t, ∀ y ∈ t, X^k ∣ A x - A y)
    (hh : ∀ x ∈ t, ∀ y ∈ t, ∀ i < e, D i x - D i y =
      PowerSeries.coeff i (kernel p * tail k (A x - A y)) +
        (L x - L y) * PowerSeries.coeff i G)
    (hn : span p + d = k) :
    ∃ U, Generated t A S B U ∧ ∀ x ∈ t, Close (d+e) (U x) (L x) := by
  obtain ⟨n,hne,hn',b,hb,hb'⟩ := good_coeff p hg hu he
  obtain ⟨V,hv⟩ := rational_approx (d+e) hb hb'
  obtain ⟨z,hz⟩ := hz
  let H (x) := V * (comb p D n x - A x)
  have hH : Generated t A S B H := Generated.scale V ((comb_generated p
    (fun i hi => hd i (hi.trans_lt hne))).sub Generated.base)
  refine ⟨_,hH.add (Generated.const (L z-H z)),fun x hx => ?_⟩
  have hc' := (tail_totals (hc x hx z hz) n).mono (show d+e ≤ k+n+1 by omega)
  have ha := hv.mul_right (L x-L z)
  rw [one_mul] at ha
  have he' := hc'.mul_left V
  rw [Close,← mul_sub] at he'
  change Close (d+e) (H x + (L z-H z)) (L x)
  rw [show H x + (L z - H z) =
    V * ((comb p D n x-comb p D n z) - (A x-A z)) + L z by unfold H; ring,
    comb_difference p (fun i hi => hh x hx z hz i (hi.trans_lt hne)),
    add_sub_right_comm, mul_add,← mul_assoc V,Close,add_sub_assoc,add_assoc]
  apply dvd_add he'
  rw [← neg_sub (L x) (L z),← sub_eq_add_neg]
  exact ha

end Conv
end StanleyM3.Disjoint
