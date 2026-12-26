module
public import StanleyM3.Cross.FirstWrong
public import StanleyM3.Disjoint.Paths

/-! Arithmetic of orders for the geometric specialization. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
abbrev TripleSeries := Fin 3 → Series
variable {n d r i j t k σ q : ℕ} {A B C' D : Series}
variable {Y Z L M U V W F G : TripleSeries}

def Hit (n : ℕ) (A : Series) : Prop := X^n ∣ A ∧ A.coeff n ≠ 0

theorem Hit.unit (h : A.coeff 0=1) : Hit 0 A :=
  ⟨by simp,h.trans_ne one_ne_zero⟩

theorem Hit.ne (h : Hit n A) : A ≠ 0 := by
  rintro rfl
  exact h.2 (coeff_zero _)

theorem Hit.bounds (h : Hit n A) (hi : X^i ∣ A) : i≤n :=
  le_of_not_gt fun hi' => h.2 (X_pow_dvd_iff.mp hi _ hi')

theorem Hit.unique (h : Hit n A) (h' : Hit d A) : n=d :=
  le_antisymm (h'.bounds h.1) (h.bounds h'.1)

theorem Hit.degree (h : Hit n A) : n ≤ A.natDegree :=
  le_of_not_gt fun hn => h.2 (coeff_eq_zero_of_natDegree_lt hn)

theorem Hit.congr (h : Hit n A) (hc : Close (n+1) A B) : Hit n B :=
  ⟨(hc.symm.mono (Nat.le_succ _)).dvd h.1,
    (hc.symm.coeff (Nat.lt_succ_self _)).trans_ne h.2⟩

theorem times_low (ha : X^n ∣ A) (hb : X^d ∣ B) : X^(n+d) ∣ A*B := by
  rw [pow_add];exact mul_dvd_mul ha hb

theorem product_coeff (ha : X^n ∣ A) (hb : X^d ∣ B) :
    (A*B).coeff (n+d)=A.coeff n * B.coeff d := by
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  rw [mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self,Nat.sub_self,
    Nat.sub_self,Obstruction.mul_0]

theorem Hit.mul (h : Hit n A) (h' : Hit d B) : Hit (n+d) (A*B) :=
  ⟨times_low h.1 h'.1,(product_coeff h.1 h'.1).trans_ne (mul_ne_zero h.2 h'.2)⟩

theorem Hit.neg (h : Hit n A) : Hit n (-A) :=
  ⟨dvd_neg.mpr h.1,by rw [coeff_neg];exact neg_ne_zero.mpr h.2⟩

theorem Hit.swap (h : Hit n (A-B)) : Hit n (B-A) := by simpa only [neg_sub] using h.neg

theorem step_low (h : X^n ∣ A) (hh : A.coeff n=0) : X^(n+1) ∣ A :=
  X_pow_dvd_iff.mpr fun i hi => by
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|he
    · exact hh
    exact X_pow_dvd_iff.mp h _ he

theorem cancel_low (h : Hit n A) (hh : X^(n+d) ∣ A*B) : X^d ∣ B := by
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have he := X_pow_dvd_iff.mp hh (n+j) (by omega)
    rw [product_coeff h.1 (X_pow_dvd_iff.mpr (fun i hi => ih i hi (by omega) :
      ∀ i<j,B.coeff i=0))] at he
    exact (mul_eq_zero.mp he).resolve_left h.2

theorem Hit.factor (h : Hit n A) (hh : Hit (n+d) (A*B)) : Hit d B := by
  have hb := cancel_low h hh.1
  refine ⟨hb,?_⟩
  have he := hh.2
  rw [product_coeff h.1 hb] at he
  exact right_ne_zero_of_mul he

theorem unit_cancel (h : A.coeff 0=1) (hh : X^n ∣ A*B) : X^n ∣ B :=
  cancel_low (Hit.unit h) (by rwa [zero_add])

theorem unit_hit (h : A.coeff 0=1) (hh : Hit n (A*B)) : Hit n B :=
  (Hit.unit h).factor (by rwa [zero_add])

theorem hit_exists (h : A≠0) : Hit A.natTrailingDegree A :=
  ⟨X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h),trailingCoeff_ne_zero.mpr h⟩

theorem geom_low {F : R} (h : Agree n F 0) : X^n ∣ geom F := by
  have hh := geom_close h
  rwa [Close,map_zero,sub_zero] at hh

theorem geom_degree {F : R} (h : (wt F).natDegree ≤ n) : (geom F).natDegree ≤ n :=
  (natDegree_map_le ..).trans h

theorem close_degree (h : Close n A B) (ha : A.natDegree<n) (hb : B.natDegree<n) : A=B := by
  ext j : 2
  by_cases hj : j<n
  · exact h.coeff hj
  rw [coeff_eq_zero_of_natDegree_lt (ha.trans_le (by omega)),
    coeff_eq_zero_of_natDegree_lt (hb.trans_le (by omega))]

theorem low_degree (h : X^n ∣ A) (ha : A.natDegree<n) : A=0 :=
  close_degree (by rwa [Close,sub_zero] : Close n A 0) ha (by simp;omega)

end StanleyM3.Cross
