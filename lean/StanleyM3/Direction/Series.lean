module
public import StanleyM3.Direction.Newton
public import StanleyM3.Cross.Room
public import StanleyM3.Pairing.SeriesOrth

/-! Embed the full original coefficient ring into its fraction field.
No geometric specialization is used, so every first weight survives. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Direction
open Finset Polynomial
open scoped Classical

open RTree M3 Interpolation
open Cross (Opening Controlled PairedMark heights top triangle)
open Pairing (Fr emb)
variable {a m s c k w H r g n : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j b p : Fin m}
variable {A B : R} {L U : Fin m → R}

abbrev S := PowerSeries Fr

def image : R →+* S :=
  Polynomial.coeToPowerSeries.ringHom.comp ((mapRingHom emb).comp wt.toRingHom)

theorem image_coeff (A : R) (i : ℕ) : PowerSeries.coeff i (image A)=emb (layer A i) :=
  Pairing.toSeries_coeff A i

theorem low_iff : t Fr^n ∣ image A ↔ Agree n A 0 := by
  rw [t,PowerSeries.X_pow_dvd_iff,agree_zero]
  simp only [image_coeff,map_eq_zero_iff _ Pairing.emb_injective]

theorem pair_iff : t Fr^n ∣ image A-image B ↔ Agree n A B := by
  rw [← map_sub,low_iff,agree_sub]

theorem image_start (h : Starts n A) :
    ∃ z : S, IsUnit z ∧ image A=t Fr^n*z := by
  obtain ⟨z,hz⟩ := low_iff.mpr h.1
  have hn := (image_coeff A n).trans_ne (Pairing.emb_ne h.2)
  rw [hz,t,PowerSeries.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff] at hn
  exact ⟨z,PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn),hz⟩

def labels (L : Fin m → R) (b i : Fin m) := image (L i)-image (L b)

theorem labels_sub (L : Fin m → R) (b i j : Fin m) :
    labels L b i-labels L b j=image (L i-L j) := by
  rw [labels,labels,sub_sub_sub_cancel_right,map_sub]

theorem arbitrary_test (h : Cross.Dual n L U) (Q : S[X]) :
    t Fr^n ∣ ∑ i,image (U i)*Q.eval (image (L i)) := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply dvd_sum
  intro r _
  have hh := dvd_mul_of_dvd_right (low_iff.mpr (h r)) (Q.coeff r)
  rw [map_sum,mul_sum] at hh
  simpa only [map_mul,map_pow,mul_left_comm (Q.coeff r)] using hh

theorem test_shift {R : Type*} [CommRing R] {x d : Fin m → R} {a : R}
    (ht : Tested x d a) (r : R) : Tested (fun i => x i-r) d a := by
  intro Q
  convert ht (Q.comp (X-C r)) using 1
  exact sum_congr rfl fun i _ => by rw [eval_comp,Polynomial.eval_sub,eval_X,eval_C]

theorem from_dual (h : Cross.Dual n L U) (b : Fin m) :
    Tested (labels L b) (fun i => image (U i)) (t Fr^n) :=
  test_shift (x:=fun i => image (L i)) (d:=fun i => image (U i)) (arbitrary_test h) (image (L b))

def nodesAt (a k : ℕ) (x : Fin m → RTree) (b) := labels (top a k x) b
def weight (x y : Fin m → RTree) (i) := image (Cross.deltaQ x y i)

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem calibrated (b : Fin m) : Exact (nodesAt a k x b) (weight x y) (t Fr^w) := by
  intro i
  obtain ⟨z,hz,he⟩ := image_start (q.normalized i)
  refine ⟨z,hz,?_⟩
  simpa only [Cross.nodal,map_prod,map_mul,weight,nodesAt,labels_sub] using he

theorem base_tests (b : Fin m) : Tested (nodesAt a k x b) (weight x y) (t Fr^w) :=
  from_dual q.dual b

theorem separate (b : Fin m) : Function.Injective (nodesAt a k x b) := by
  intro i j he
  by_contra h
  have hv := congrArg (PowerSeries.coeff (heights k x i j))
    (sub_eq_zero.mpr he)
  rw [nodesAt,labels_sub,image_coeff,map_zero] at hv
  exact Pairing.emb_ne (q.top_contact h).2 hv

theorem near (b i : Fin m) : red Fr (nodesAt a k x b i)=0 := by
  apply PowerSeries.X_dvd_iff.mp
  rw [← pow_one PowerSeries.X,nodesAt,labels,pair_iff]
  by_cases h : i=b
  · subst i; exact Agree.refl _ _
  exact (agree_sub.mp (q.top_contact h).1).mono (q.hpos.trans_le (q.between h).1)

end StanleyM3.Direction
