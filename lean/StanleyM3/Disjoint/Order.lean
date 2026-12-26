module
public import StanleyM3.Disjoint.GeoMoments
public import StanleyM3.Disjoint.Adjacent

/-! Congruence and contact in a single finite cost parameter. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
abbrev Series := ℚ[X][X]
variable {K : Type} [CommRing K] {m n j : ℕ} {F G A B : K[X]}

def Close (n : ℕ) (F G : K[X]) := X^n ∣ F-G

namespace Close
theorem refl (n : ℕ) (F : K[X]) : Close n F F := by simp [Close]

theorem symm (h : Close n F G) : Close n G F := by
  rw [Close,← neg_sub,dvd_neg]
  exact h

theorem trans (h : Close n F G) (h' : Close n G A) : Close n F A := by
  rw [Close,← sub_add_sub_cancel F G A]
  exact dvd_add h h'

theorem mono (h : Close n F G) (hm : m ≤ n) : Close m F G :=
  dvd_trans (pow_dvd_pow _ hm) h

theorem coeff (h : Close n F G) (hj : j < n) : F.coeff j = G.coeff j := by
  rw [← sub_eq_zero,← coeff_sub]; exact X_pow_dvd_iff.mp h j hj

theorem of_coeff (h : ∀ j < n, F.coeff j = G.coeff j) : Close n F G := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [coeff_sub,h j hj,sub_self]

theorem add (h : Close n F G) (h' : Close n A B) : Close n (F+A) (G+B) := by
  rw [Close,add_sub_add_comm]
  exact dvd_add h h'

theorem sub (h : Close n F G) (h' : Close n A B) : Close n (F-A) (G-B) := by
  rw [Close,sub_sub_sub_comm]
  exact dvd_sub h h'

theorem mul_left (h : Close n F G) (A : K[X]) : Close n (A*F) (A*G) := by
  rw [Close,← mul_sub]; exact dvd_mul_of_dvd_right h _

theorem mul_right (h : Close n F G) (A : K[X]) : Close n (F*A) (G*A) := by
  rw [Close,← sub_mul]; exact dvd_mul_of_dvd_left h _

theorem mul (h : Close n F G) (h' : Close n A B) : Close n (F*A) (G*B) :=
  (h.mul_right A).trans (h'.mul_left G)

theorem pow (h : Close n F G) (j : ℕ) : Close n (F^j) (G^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact refl ..
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum {ι : Type} (s : Finset ι) {f g : ι → K[X]}
    (h : ∀ i ∈ s, Close n (f i) (g i)) :
    Close n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Close,← sum_sub_distrib]
  exact dvd_sum h

theorem times (h : Close n F G) (hd : X^m ∣ A) : Close (n+m) (F*A) (G*A) := by
  rw [Close,pow_add,← sub_mul]
  exact mul_dvd_mul h hd

theorem dvd (h : Close n F G) (hg : X^n ∣ G) : X^n ∣ F :=
  (dvd_sub_left hg).mp h

theorem of_dvd (hf : X^n ∣ F) (hg : X^n ∣ G) : Close n F G := dvd_sub hf hg

theorem plus (h : X^n ∣ G) (F : K[X]) : Close n (F+G) F := by
  rw [Close,add_sub_cancel_left]; exact h

theorem inc (h : Close n F G) (he : F.coeff n = G.coeff n) : Close (n+1) F G := by
  apply of_coeff
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
  · exact he
  exact h.coeff hj

end Close

theorem edge (F G : K[X]) (hf : X^n ∣ F) :
    (F*G).coeff n = F.coeff n * G.coeff 0 := by
  obtain ⟨F,rfl⟩ := hf
  rw [mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,Obstruction.mul_0]

theorem left_edge (F G : K[X]) (hg : X^n ∣ G) :
    (F*G).coeff n = F.coeff 0 * G.coeff n := by rw [mul_comm,edge G F hg,mul_comm]

theorem Close.edge (h : Close n F G) (A : K[X]) :
    (F*A).coeff n - (G*A).coeff n = (F.coeff n-G.coeff n)*A.coeff 0 := by
  rw [← coeff_sub,← sub_mul,Disjoint.edge _ _ h,coeff_sub]

theorem Close.cancel [IsDomain K] (h : Close n (A*F) (A*G)) (ha : A.coeff 0 ≠ 0) :
    Close n F G := by
  apply Close.of_coeff
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he : Close j F G := Close.of_coeff (fun i hi => ih i hi (by omega))
    have hh := h.coeff hj
    rw [mul_comm A,mul_comm A] at hh
    have hz := he.edge A
    rw [hh,sub_self] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right ha)

theorem Close.left_cancel [IsDomain K] (h : Close n (A*F) (B*G)) (ha : Close n A B)
    (hn : A.coeff 0 ≠ 0) : Close n F G := (h.trans (ha.symm.mul_right G)).cancel hn

theorem mono_dvd (hf : X^n ∣ F) (hm : m ≤ n) : X^m ∣ F := dvd_trans (pow_dvd_pow _ hm) hf

theorem geom_close {F G : R} (hh : Agree n F G) : Close n (geom F) (geom G) :=
  Close.of_coeff fun j hj => by rw [geom_coeff,geom_coeff,hh _ hj]

theorem geom_pure {F : R} (hf : Pure n F) : geom F = C (HFT.High.barR F)*X^n := by
  change (wt F).map _ = _
  rw [hf,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]

theorem geom_layer (F : R) (j : ℕ) : geom (layer F j) = C ((geom F).coeff j) * X^j := by
  rw [geom_pure (layer_pure ..),geom_coeff]

theorem geom_zero {F : R} (h : layer F 0 = 1) : (geom F).coeff 0 = 1 := by
  rw [geom_coeff,h,map_one]

end StanleyM3.Disjoint
