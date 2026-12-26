module
public import StanleyM3.Three.OldWeights

/-! Two annihilating rows determine the first non-proportional
coefficient of the path increments. Equal orders at t = 1 then
force one more coefficient of space in the old segment. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {H : Series}

theorem peel_order {K : Type} [CommRing K] [IsDomain K] {F G : K[X]}
    (hF : X^i ∣ F) (hf : F.coeff i ≠ 0) (h : X^(i+n) ∣ F*G) :
    X^n ∣ G := by
  obtain ⟨A,hA⟩ := hF
  rw [hA,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hf
  rw [hA,mul_assoc] at h
  have hc : Close n (A*G) (A*0) := by rw [Close,mul_zero,sub_zero]; exact cancel_x h
  simpa [Close] using hc.cancel hf

theorem extra_degree {K : Type} [CommRing K] {F : K[X]}
    (hv : X^n ∣ F) (hn : F.coeff n ≠ 0) (he : F.eval 1 = 0) : n < F.natDegree := by
  by_contra! hd
  have hc : F = C (F.coeff n)*X^n := by
    ext i : 2
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy i n with hi|rfl|hi
    · rw [ite_eq_right hi.ne,X_pow_dvd_iff.mp hv _ hi]
    · rw [ite_eq_left rfl]
    rw [ite_eq_right hi.ne',coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
  exact hn (by simpa using (show eval 1 (C (F.coeff n)*X^n)=0 from
    (congrArg (eval 1) hc).symm.trans he))

def oldMinor (P : Record q) (D : Deck 3 l h) :=
  C (leadD P D 2) * pairedDiff D P.Rseg 1 - C (leadD P D 1)*pairedDiff D P.Rseg 2

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem R_head (i : Fin 3) :
    X^e ∣ pairedDiff D P.Rseg i ∧ (pairedDiff D P.Rseg i).coeff e = leadD P D i := by
  have ht := T.old i
  have hh := ht.R_head T.trail
  have hc := ht.R_close T.trail
  rw [T.actual] at hc hh
  refine ⟨hc.symm,?_⟩
  rw [pairedDiff,← neg_sub,coeff_neg,hh,← T.D_lead i,pairedDiff,T.prev ht.left,T.prev ht.right,
    ← coeff_neg,neg_sub]

theorem R_minor :
    Close (w+1) (variation P e D 1 * oldMinor P D) (-(plusSum P e D * pairedDiff D P.Rseg 2)) := by
  have hh := dvd_mul_of_dvd_right T.against_R.three (C (leadD P D 2))
  rw [variation_base,zero_mul,zero_add] at hh
  rw [Close,oldMinor,plusSum,Fin.sum_univ_three,variation_base,mul_zero,zero_add]
  convert hh using 1
  ring

theorem R_contact : X^(e+σ) ∣ oldMinor P D ∧ (oldMinor P D).coeff (e+σ) ≠ 0 := by
  have he : σ+(e+σ)=w := by have := T.crit_order;omega
  have h₁ := T.xi_ne (by decide : (1:Fin 3) ≠ 0)
  have h₂ := T.R_head 2
  have h₃ := x_order T.plus_low h₂.1
  have ho : 2*σ+e = w := by omega
  rw [ho] at h₃
  have hf : X^(e+σ) ∣ oldMinor P D :=
    peel_order (T.S_low 1) h₁ (by rw [he];exact (T.R_minor.mono (Nat.le_succ _)).dvd (dvd_neg.mpr h₃))
  have hv := T.R_minor.coeff (Nat.lt_succ_self _)
  rw [show w = _ from he.symm,coeff_cross (T.S_low _) hf,coeff_neg,
    show σ+(e+σ)=2*σ+e by omega,coeff_cross T.plus_low h₂.1,T.plus_coeff,h₂.2] at hv
  refine ⟨hf,fun h => ?_⟩
  rw [h,mul_zero] at hv
  exact neg_ne_zero.mpr (mul_ne_zero T.row.ne (T.D_ne 2)) hv.symm

theorem depth_room : e+σ+2 ≤ P.d := by
  have hz (i) : (pairedDiff D P.Rseg i).eval 1=0 :=
    Conv.eval_equal ((P.order (T.index.left_all i)).trans (P.order (T.index.right_all i)).symm)
  have hd (i) : (pairedDiff D P.Rseg i).natDegree < P.d :=
    (natDegree_sub_le ..).trans_lt (max_lt
      ((geom_P_degree _).trans_eq (P.order (T.index.left_all i)))
      ((geom_P_degree _).trans_eq (P.order (T.index.right_all i))))
  have hu : (oldMinor P D).natDegree < P.d :=
    (natDegree_sub_le ..).trans_lt (max_lt
      ((natDegree_C_mul_le ..).trans_lt (hd 1)) ((natDegree_C_mul_le ..).trans_lt (hd 2)))
  have ht : (oldMinor P D).eval 1=0 := by
    rw [oldMinor,eval_sub,eval_mul,eval_mul,hz,hz,mul_zero,mul_zero,sub_zero]
  have := extra_degree T.R_contact.1 T.R_contact.2 ht
  omega

end TripleFrame
end StanleyM3.Three
