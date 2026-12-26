module
public import StanleyM3.Disjoint.Multiplicity
public import StanleyM3.Disjoint.Order

/-! The pole at a line of repeated residue points. Working recursively
with one linear factor at a time gives positive rational coefficients
of the truncated reciprocal without introducing a fraction field. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
open Polynomial
variable {K : Type} [CommRing K]
variable {H : Series} {Φ : ℚ[X]} {I : Finset (Fin m)} {r : Fin m → ℚ}

def alongLine (r : Fin m → ℚ) (i : Fin m) : Series := C (C (r i)*X) + X

theorem line_zero (H : Series) (a : ℚ) :
    (H * (C (C a * X) + X)).coeff 0 = H.coeff 0 * (C a * X) := by
  rw [mul_add,coeff_add,coeff_mul_C,coeff_mul_X_zero,add_zero]

theorem line_coeff (H : Series) (a : ℚ) (j : ℕ) :
    (H * (C (C a * X) + X)).coeff (j+1) =
      H.coeff (j+1) * (C a * X) + H.coeff j := by
  rw [mul_add,coeff_add,coeff_mul_C,coeff_mul_X]

theorem reciprocal_step (hr : ∀ i ∈ I, 0 < r i)
    (he : Close n (H * ∏ i ∈ I, alongLine r i) (C Φ)) :
    ∀ j < n, ∃ c : ℚ, 0 ≤ c ∧ (I.Nonempty → 0 < c) ∧
      (-X)^j * H.coeff j = H.coeff 0 * C c := by
  induction I using Finset.induction_on generalizing H with
  | empty =>
    rw [prod_empty,mul_one] at he
    intro j hj
    rcases j.eq_zero_or_pos with rfl|hp
    · exact ⟨1,by norm_num,fun _ => by norm_num,by simp⟩
    exact ⟨0,by norm_num,by simp,by rw [he.coeff hj,coeff_C,ite_eq_right hp.ne'];simp⟩
  | @insert i s hi ih =>
    have ha := hr i (mem_insert_self ..)
    rw [prod_insert hi,← mul_assoc] at he
    have hh := ih (fun j hj => hr j (mem_insert_of_mem hj)) he
    intro j hj
    induction j with
    | zero => exact ⟨1,by norm_num,fun _ => by norm_num,by simp⟩
    | succ j step =>
      obtain ⟨b,hb,_,he'⟩ := hh _ hj
      obtain ⟨c,_,hc,hc'⟩ := step (by omega)
      have hp := add_pos_of_nonneg_of_pos hb (div_pos (hc (insert_nonempty ..)) ha)
      refine ⟨b+c/r i,hp.le,fun _ => hp,?_⟩
      apply mul_right_cancel₀ (mul_ne_zero (C_ne_zero.mpr ha.ne') (X_ne_zero : (X:ℚ[X]) ≠ 0))
      rw [alongLine,line_coeff,line_zero,pow_succ] at he'
      have ht : C (c/r i) * (C (r i) : ℚ[X]) = C c := by
        rw [← map_mul,div_mul_cancel₀ _ ha.ne']
      rw [map_add C,pow_succ]
      linear_combination he' + X * hc' - H.coeff 0 * X * ht

theorem line_divides (hr : ∀ i ∈ I, 0 < r i) (hi : I.Nonempty) (hj : 0 < n)
    (he : Close n (H * ∏ i ∈ I, alongLine r i) (C Φ)) :
    X^(I.card+n-1) ∣ Φ := by
  obtain ⟨b,_,hb,he'⟩ := reciprocal_step hr he (n-1) (by omega)
  have hdiv : X^(n-1) ∣ H.coeff 0 := by
    refine ⟨C b⁻¹ * C ((-1:ℚ)^(n-1)) * H.coeff (n-1),?_⟩
    rw [map_pow,map_neg,map_one,show -(X:ℚ[X])=(-1)*X by ring,mul_pow] at *
    have hn : C b * (C b⁻¹ : ℚ[X]) = 1 := by rw [← map_mul,mul_inv_cancel₀ (hb hi).ne',map_one]
    linear_combination -C b⁻¹ * he' - H.coeff 0 * hn
  have hh := he.coeff hj
  rw [Obstruction.mul_0,coeff_C_zero] at hh
  rw [← hh,mul_comm,show I.card+n-1=I.card+(n-1) by omega,pow_add]
  refine mul_dvd_mul ?_ hdiv
  simp only [coeff_zero_eq_eval_zero,eval_prod,alongLine,eval_add,eval_C,eval_X,add_zero,
    prod_mul_distrib,prod_const]
  exact dvd_mul_left _ _

end StanleyM3.Disjoint.Plot
