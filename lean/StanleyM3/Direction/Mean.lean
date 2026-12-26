module
public import StanleyM3.Direction.Series

/-! The paired derivative bound lets one pass between the mean contact
and the contact of the left column. The original mixed moment estimate
then tests the scaled mean against every integral polynomial. -/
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


def raw (r : ℕ) (x y : Fin m → RTree) (i : Fin m) :=
  M3.slope r (x i)+M3.slope r (y i)

def mean (r : ℕ) (x y : Fin m → RTree) (i : Fin m) :=
  image (raw r x y i)*PowerSeries.C ((2:Fr)⁻¹)

theorem twice (r : ℕ) (x y : Fin m → RTree) (i : Fin m) :
    2*mean r x y i=image (raw r x y i) := by
  rw [mean,mul_left_comm,← show PowerSeries.C (2:Fr)=(2:S) by rw [map_ofNat],
    ← map_mul,mul_inv_cancel₀ two_ne_zero,map_one,mul_one]

def Contacts (k r g : ℕ) (x y : Fin m → RTree) :=
  ∀ i j,i≠j → Agree (heights k x i j-g) (raw r x y i) (raw r x y j)

theorem mean_iff : t Fr^n ∣ mean r x y i-mean r x y j ↔
    Agree n (raw r x y i) (raw r x y j) := by
  have hu : IsUnit (2:S) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_ofNat]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  rw [← hu.dvd_mul_left,mul_sub,twice,twice,pair_iff]

theorem scaled_test {R : Type*} [CommRing R] {a b : R} {x d : Fin m → R}
    (h : Tested x d a) (c : R) (hc : b∣a*c) : Tested x (fun i => d i*c) b := by
  intro P
  have he := hc.trans (mul_dvd_mul (h P) (dvd_refl c))
  rw [sum_mul] at he
  simpa only [mul_right_comm _ c] using he

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem control (hl : k<r) (hu : r≤a)
    (hp : ∀ i,Agree (Cross.orders x y i) (M3.slope r (x i)) (M3.slope r (y i)))
    (h : Contacts k r g x y) : Controlled a k r g x y := by
  refine ⟨hl,hu,hp,?_⟩
  intro i j hj
  have hd := (q.between hj).2
  have he (b : Fin m) : Agree (heights k x i j-g) (2 • M3.slope r (x b)) (raw r x y b) := by
    rw [two_smul,raw]
    exact (Agree.refl _ _).add ((hp b).mono (by have := (q.order_bounds b).1;omega))
  exact Agree.cancel_smul (by decide : 2≠0) ((he i).trans ((h i j hj).trans (he j).symm))

theorem mean_test (hr : Controlled a k r g x y) (b : Fin m) :
    Tested (nodesAt a k x b) (fun i => weight x y i*(t Fr^g*mean r x y i)) (t Fr^w*1) := by
  have hv := from_dual (hr.mean_dual q) b
  have ht : t Fr^w*1 ∣ t Fr^(w-g)*(t Fr^g*PowerSeries.C ((2:Fr)⁻¹)) := by
    rw [mul_one,← mul_assoc,← pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have he := scaled_test hv _ ht
  unfold nodesAt
  convert he using 1
  funext i
  rw [weight,mean,raw,map_mul]
  ring

theorem fit (hr : Controlled a k r g x y) (b : Fin m) :
    ∃ P : S[X],P.natDegree<m ∧
      ∀ i,P.eval (nodesAt a k x b i)=t Fr^g*mean r x y i := by
  have hm : 0<m := b.pos
  obtain ⟨P,hP,he⟩ := interpolate hm (pow_ne_zero _ t_nonzero) (calibrated q b)
    (base_tests q b) (mean_test q hr b)
  exact ⟨P,hP,fun i => by rw [he,one_mul]⟩

end StanleyM3.Direction
