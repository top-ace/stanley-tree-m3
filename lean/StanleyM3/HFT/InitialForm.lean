module
public import StanleyM3.HFT.PureExtension
public import StanleyM3.HFT.SmallIndices
public import Mathlib.RingTheory.Algebraic.Basic
@[expose] public section
open Polynomial
noncomputable section
namespace StanleyM3.HFT.Unused
variable {K E : Type} [Field K] [Field E] {r h : ℕ}

/-- In K[T][S], substitute S = ZT, taking T as the outer variable. -/
def scale : K[X][X] →+* K[X][X] := eval₂RingHom (mapRingHom C) (C X * X)

theorem scale_C (P : K[X]) : scale (C P) = P.map C := eval₂_C _ _

theorem scale_S (P : K[X]) : scale (P.map C) = (P.map C).comp (C X * X) := by
  have e : scale.comp (mapRingHom C) =
      (eval₂RingHom C (C X * X)).comp (mapRingHom (C : K →+* K[X])) := by
    apply Polynomial.ringHom_ext
    · intro a
      change scale ((C a).map C) = eval₂ C (C X * X) ((C a).map C)
      rw [Polynomial.map_C,scale_C,Polynomial.map_C,eval₂_C]
    · change scale (X.map (C : K →+* K[X])) = eval₂ C (C X * X) (X.map C)
      rw [Polynomial.map_X,eval₂_X]
      exact eval₂_X _ _
  exact DFunLike.congr_fun e P

def top (P : K[X][X]) := (scale P).leadingCoeff

theorem top_mul (P Q : K[X][X]) : top (P * Q) = top P * top Q := by
  rw [top,map_mul,leadingCoeff_mul]; rfl

theorem top_dvd {P Q : K[X][X]} (hd : P ∣ Q) : top P ∣ top Q := by
  obtain ⟨B,rfl⟩ := hd
  rw [top_mul]; exact dvd_mul_right _ _

theorem top_formula (P Q : K[X]) (hp : P.natDegree ≤ h) (hq : Q.natDegree ≤ h)
    (hn : C (P.coeff h) * X^h + C (Q.coeff h) ≠ 0) :
    top (P.map C + C Q) = C (P.coeff h) * X^h + C (Q.coeff h) := by
  have he (n : ℕ) : (scale (P.map C + C Q)).coeff n =
      C (P.coeff n)*X^n + C (Q.coeff n) := by
    rw [map_add,scale_S,scale_C,coeff_add,comp_C_mul_X_coeff,coeff_map,coeff_map]
  have hd : (scale (P.map C + C Q)).natDegree ≤ h := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hlt
    rw [he,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt hlt),map_zero,zero_mul,zero_add]
  exact (congrArg _ (natDegree_eq_of_le_of_coeff_ne_zero hd
    (fun e => hn ((he h).symm.trans e)))).trans (he h)

theorem top_difference {P : K[X]} (hm : P.Monic) (hr : 0 < P.natDegree) :
    top (P.map C - C P) = X^P.natDegree - 1 := by
  have hn : (X : K[X])^P.natDegree - 1 ≠ 0 := by
    intro he
    have := congrArg natDegree (sub_eq_zero.mp he)
    simp [hr.ne'] at this
  rw [sub_eq_add_neg,← map_neg,top_formula P (-P) le_rfl (by simp)]
  all_goals simp only [coeff_neg,hm.coeff_natDegree,map_neg,map_one,one_mul,← sub_eq_add_neg]
  exact hn

/-- The obstruction at infinity: every factor on the right has a
nonvanishing initial form at the chosen direction. -/
theorem no_product (P : K[X]) (hm : P.Monic) (hr : 0 < P.natDegree)
    (φ : K →+* E) (ζ : E) (hζ : ζ^P.natDegree = 1) (s : Multiset K[X][X])
    (hs : ∀ q ∈ s, eval₂ φ ζ (top q) ≠ 0) (hd : P.map C - C P ∣ s.prod) : False := by
  have hn : eval₂ φ ζ (top s.prod) ≠ 0 := by
    clear hd
    induction s using Multiset.induction_on with
    | empty => simp [top]
    | cons a b ih =>
      rw [Multiset.prod_cons,top_mul,eval₂_mul]
      exact mul_ne_zero (hs a (by simp)) (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)))
  obtain ⟨w,hw⟩ := top_dvd hd
  apply hn
  rw [hw,top_difference hm hr,eval₂_mul,eval₂_sub,eval₂_pow,eval₂_X,hζ,eval₂_one,sub_self,zero_mul]


/-- A smaller partner, or a maximal partner after subtracting the
chosen maximal polynomial. The second component multiplies p_h. -/
def Good (h : ℕ) (a : K[X] × K) : Prop :=
  a.1 ≠ 0 ∧ (a.2 = 0 ∨ (a.1.natDegree ≤ h ∧ a.1.coeff h = a.2))

def liftPartner (u : K[X]) (a : K[X] × K) : K[X][X] :=
  a.1.map C + C (C a.2 * u)

theorem nonvanishing (φ : K →+* E) (ζ : E) (hζ : ζ ≠ 0)
    (hh : ζ^h ≠ 1) (u : K[X]) (hu : u.natDegree ≤ h) (he : u.coeff h = -1)
    (a : K[X] × K) (ha : Good h a) : eval₂ φ ζ (top (liftPartner u a)) ≠ 0 := by
  obtain ⟨ha,hcase⟩ := ha
  by_cases h0 : a.2 = 0
  · have hn : C (a.1.coeff a.1.natDegree) * X^a.1.natDegree +
        C ((C a.2 * u).coeff a.1.natDegree) ≠ 0 := by
      simp [h0,ha]
    rw [liftPartner,top_formula _ _ le_rfl (by simp [h0]) hn]
    simp [h0,eval₂_mul,eval₂_pow,eval₂_C,ha,hζ]
  · obtain ⟨hd,hc⟩ := hcase.resolve_left h0
    have hn : eval₂ φ ζ (C (a.1.coeff h) * X^h +
        C ((C a.2 * u).coeff h)) ≠ 0 := by
      rw [coeff_C_mul,he,hc,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_C,
        mul_neg_one,map_neg,← sub_eq_add_neg,← mul_sub_one]
      exact mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr h0) (sub_ne_zero.mpr hh)
    rw [liftPartner,top_formula _ _ hd ((natDegree_C_mul_le _ _).trans hu)
      (fun e => hn (by rw [e,eval₂_zero]))]
    exact hn

end StanleyM3.HFT.Unused
