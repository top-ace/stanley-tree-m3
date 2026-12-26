module
public import StanleyM3.Shared.OnePair

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Polynomial.Bivariate
variable {S : Type} [CommRing S]

def incline (P Q : S[X]) : S[X][X] := P.map C + C X * Q.map C

def branch (P Q : S[X]) : S[X][X][X] :=
  P.map (C.comp C) + C (C X) + C X * Q.map (C.comp C)

def plane (A B : RTree → S[X]) (l : Multiset RTree) := (l.map fun y => branch (A y) (B y)).prod

theorem branch_cycle (P Q : S[X]) :
    cycle (C (C P + X) + X*C (C Q)) = branch P Q := by
  rw [cycle_eq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,
    Polynomial.map_C,branch]
  simp only [AlgHom.toRingHom_eq_coe,AlgEquiv.coe_toAlgHom,AlgHom.coe_toRingHom,
    map_add,map_mul,swap_Y,swap_C,Polynomial.map_map,Polynomial.map_C]

theorem plane_eq (A B : RTree → S[X]) (l : Multiset RTree) :
    plane A B l = cycle (board A B l) := by
  rw [plane,board,lin,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => (branch_cycle _ _).symm)

def atLine (P : S[X][X]) : S[X][X][X] →+* S[X][X] :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (C.comp C) P) (C X)) X

theorem atLine_t (P : S[X][X]) : atLine P X = X := eval₂_X _ _
theorem atLine_W (P : S[X][X]) : atLine P (C X) = C X := (eval₂_C _ _).trans (eval₂_X _ _)
theorem atLine_x (P : S[X][X]) : atLine P (C (C X)) = P :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_X _ _))

theorem atLine_const (P : S[X][X]) (c : S) :
    atLine P (C (C (C c))) = C (C c) :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_C _ _))

theorem atLine_series (P : S[X][X]) (F : S[X]) :
    atLine P (F.map (C.comp C)) = F.map C := by
  induction F using Polynomial.induction_on' with
  | add A B ha hb => rw [Polynomial.map_add,map_add,ha,hb,Polynomial.map_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,RingHom.comp_apply,map_mul,map_pow,atLine_t,atLine_const,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]

theorem atLine_branch (P : S[X][X]) (A B : S[X]) :
    atLine P (branch A B) = incline A B + P := by
  rw [branch,map_add,map_add,map_mul,atLine_series,atLine_x,atLine_W,atLine_series,
    incline,add_right_comm]

theorem atLine_plane (P : S[X][X]) (A B : RTree → S[X]) (l : Multiset RTree) :
    atLine P (plane A B l) = (l.map fun x => incline (A x) (B x)+P).prod := by
  rw [plane,map_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,atLine_branch]

def atRoot (p : S[X]) : S[X][X] →+* S[X] := eval₂RingHom (eval₂RingHom C p) X
theorem root_X (p : S[X]) : atRoot p X = X := eval₂_X _ _
theorem root_C (p F : S[X]) : atRoot p (C F) = eval₂ C p F := eval₂_C _ _

theorem atLine_zero (P : S[X][X]) (F : S[X][X]) :
    (atLine P (C F)).coeff 0 = atRoot (P.coeff 0) F := by
  have hc (G : S[X]) : (atLine P (C (C G))).coeff 0 = eval₂ C (P.coeff 0) G := by
    induction G using Polynomial.induction_on' with
    | add A B ha hb =>
      rw [map_add,map_add,map_add,coeff_add,ha,hb,eval₂_add]
    | monomial i c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
        atLine_x,atLine_const,← constantCoeff_apply,map_mul,map_pow,constantCoeff_apply,
        constantCoeff_apply,coeff_C_zero,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  induction F using Polynomial.induction_on' with
  | add A B ha hb => rw [map_add,map_add,coeff_add,ha,hb,map_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,atLine_W,
      ← constantCoeff_apply,map_mul,map_pow,constantCoeff_apply,constantCoeff_apply,
      coeff_C_zero,hc,map_mul,map_pow,root_X,root_C]

theorem atLine_lead (P : S[X][X]) {F : S[X][X][X]} (h : X^i ∣ F) :
    (atLine P F).coeff i = atRoot (P.coeff 0) (F.coeff i) := by
  obtain ⟨G,rfl⟩ := h
  rw [map_mul,map_pow,atLine_t,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
  have e : X ∣ G-C (G.coeff 0) := X_dvd_iff.mpr (by rw [coeff_sub,coeff_C_zero,sub_self])
  have he := map_dvd (atLine P) e
  rw [atLine_t,map_sub,X_dvd_iff,coeff_sub,atLine_zero,sub_eq_zero] at he
  exact he

end StanleyM3.Shared
