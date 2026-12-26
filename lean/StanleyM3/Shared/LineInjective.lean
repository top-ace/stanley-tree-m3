module
public import StanleyM3.Shared.Moving

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S]

theorem atRoot_zero (p : S[X]) (F : S[X][X]) :
    (atRoot p F).coeff 0 = (F.coeff 0).eval (p.coeff 0) := by
  have hc (G : S[X]) : (atRoot p (C G)).coeff 0 = G.eval (p.coeff 0) := by
    rw [root_C]
    induction G using Polynomial.induction_on' with
    | add A B ha hb => rw [eval₂_add,coeff_add,ha,hb,eval_add]
    | monomial i c =>
      rw [eval₂_monomial,coeff_C_mul,← constantCoeff_apply,map_pow,constantCoeff_apply,eval_monomial]
  have e : X ∣ F-C (F.coeff 0) := X_dvd_iff.mpr (by rw [coeff_sub,coeff_C_zero,sub_self])
  have he := map_dvd (atRoot p) e
  rw [root_X,map_sub,X_dvd_iff,coeff_sub,hc,sub_eq_zero] at he
  exact he

theorem atRoot_lead (p : S[X]) {F : S[X][X]} (h : X^i ∣ F) :
    (atRoot p F).coeff i = (F.coeff i).eval (p.coeff 0) := by
  obtain ⟨G,rfl⟩ := h
  rw [map_mul,map_pow,root_X,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,atRoot_zero]

def Thin (P : S[X][X]) : Prop := ∀ j r i, (P.coeff j).coeff r ≠ 0 →
    (P.coeff j).coeff i ≠ 0 → i ≤ r

variable [IsDomain S]

theorem Thin.unique {P : S[X][X]} (t : Thin P) {p : S[X]} (hp : p.coeff 0 ≠ 0)
    (he : atRoot p P = 0) : P = 0 := by
  suffices ∀ j, P.coeff j = 0 from by ext j : 2; rw [this,coeff_zero]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hh := atRoot_lead p (X_pow_dvd_iff.mpr ih)
    rw [he,coeff_zero] at hh
    by_contra hv
    let d := (P.coeff j).natTrailingDegree
    have hd : (P.coeff j).coeff d ≠ 0 := trailingCoeff_ne_zero.mpr hv
    have hm : P.coeff j = C ((P.coeff j).coeff d)*X^d := by
      ext i : 2
      rw [coeff_C_mul_X_pow]
      split
      · next e => rw [e]
      next e =>
        by_contra h₀
        exact e (le_antisymm (t j _ _ hd h₀) (t j _ _ h₀ hd))
    rw [hm,eval_mul,eval_C,eval_pow,eval_X] at hh
    exact (mul_ne_zero hd (pow_ne_zero d hp)) hh.symm

theorem atLine_injective {F : S[X][X][X]} {P : S[X][X]} (hp : (P.coeff 0).coeff 0 ≠ 0)
    (hh : ∀ i < n, Thin (F.coeff i)) (h : X^n ∣ atLine P F) : X^n ∣ F := by
  apply X_pow_dvd_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hx := X_pow_dvd_iff.mp h i hi
    rw [atLine_lead P (X_pow_dvd_iff.mpr (fun r hr => ih r hr (hr.trans hi)))] at hx
    exact (hh i hi).unique hp hx

end StanleyM3.Shared
