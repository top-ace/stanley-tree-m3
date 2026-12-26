module
public import StanleyM3.Scaled.Second
public import StanleyM3.Interpolation.Nodes

/-! The unscaled residue polynomial fixes the order of the diagonal
product. The genuine-root window then transfers this order to all
arguments with the scaled mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open scoped Classical
variable {F : Type*} [Field F] [CharZero F]
variable {m n c u L w f : ℕ} {i b : Fin m}

variable {A A' E M D η τ y z : Fin m → PowerSeries F}
variable {H Q P : (PowerSeries F)[X]} {a : F}


def offset {R : Type*} [CommRing R] (E : Fin m → R) (b : Fin m) (i : Fin m) := E i-E b

def Leading (E A A' : Fin m → PowerSeries F) (b : Fin m) (w : ℕ) :=
  ∃ (H : (PowerSeries F)[X]) (a : F), a≠0 ∧ H.map (red F)=C a ∧
    row (offset E b) (A-A')=C (t F^w)*H

def Window (E A A' : Fin m → PowerSeries F) (b : Fin m) (c n : ℕ) :=
  (∀ q, t F^n ∣ ∏ j,(A b-A' j+t F^c*q*(E b-E j))) →
    ∀ p q, t F^n ∣ gap E A A' p (t F^c*q)

omit [CharZero F] in
theorem at_base (h : row (offset E b) (A-A')=C (t F^w)*H) :
    (A b-A' b)*(∏ j ∈ univ.erase b,(E b-E j))=t F^w*H.eval 0 := by
  have he := eval_row (offset E b) (A-A') b
  rw [h,eval_mul,eval_C,eval_deriv_nodes,except,eval_prod,Pi.sub_apply] at he
  simpa only [eval_sub,eval_X,eval_C,offset,sub_sub_sub_cancel_right,sub_self,zero_sub,neg_sub] using he.symm

omit [CharZero F] in
theorem scale_floor (hl : Leading E A A' b w)
    (hD : t F^L ∣ A b-A' b) (hx : ∀ i,t F^u ∣ E i-E b) :
    L+(m-1)*u≤w := by
  obtain ⟨H,a,ha,hH,he⟩ := hl
  have hn : red F (H.eval 0)≠0 := by
    rw [← eval_map_apply,hH,eval_C];exact ha
  have hv : t F^((m-1)*u) ∣ ∏ j ∈ univ.erase b,(E b-E j) := by
    have hb (j : Fin m) (hj : j ∈ univ.erase b) : t F^u ∣ E b-E j := by
      rw [← neg_sub];exact dvd_neg.mpr (hx j)
    have hh := prod_dvd_prod_of_dvd (fun _ => t F^u) (fun j => E b-E j) hb
    rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,← pow_mul,
      Nat.mul_comm u] at hh
    exact hh
  have hh := mul_dvd_mul hD hv
  rw [← pow_add,at_base he] at hh
  by_contra! hw
  apply hn
  simpa only [t,PowerSeries.coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff] using PowerSeries.X_pow_dvd_iff.mp hh w hw

omit [CharZero F] in
theorem root_cost (hl : Leading E A A' b w)
    (hcross : ∀ j,b≠j → t F^c*(E b-E j) ∣ A b-A' j)
    (hw : Window E A A' b c (w+(m-1)*c)) :
    ∀ p q, t F^(w+(m-1)*c) ∣ gap E A A' p (t F^c*q) := by
  obtain ⟨H,a,ha,hH,he⟩ := hl
  apply hw
  intro q
  rw [← mul_prod_erase _ _ (mem_univ b),sub_self,mul_zero,add_zero]
  have hd : t F^(w+(m-1)*c) ∣ (A b-A' b)*∏ j ∈ univ.erase b,t F^c*(E b-E j) := by
    rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      ← pow_mul,Nat.mul_comm c,mul_left_comm,at_base he,pow_add,mul_comm (t F^w)]
    exact ⟨H.eval 0,by ring⟩
  apply hd.trans
  apply mul_dvd_mul (dvd_refl _)
  refine prod_dvd_prod_of_dvd _ _ fun j hj => dvd_add (hcross j (mem_erase.mp hj).1.symm) ?_
  exact ⟨q,by ring⟩

end StanleyM3.Scaled
