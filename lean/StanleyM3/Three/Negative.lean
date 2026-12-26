module
public import StanleyM3.Three.OldDegree

/-! The earlier slope gives the negative of the critical coefficient.
The sign follows by a two-column elimination, without division by a
residue or a power-series change of basis. -/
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

def eSum (P : Record q) (e z σ : ℕ) (D : Deck 3 l h) :=
  ∑ i, C (xi P e σ D i) * pairedDiff D (deriv z) i

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem ortho_two :
    C (xi P e σ D 1) * C (leadD P D 1) +
    C (xi P e σ D 2) * C (leadD P D 2) = (0 : Series) := by
  have ht := T.orthogonal
  rw [Fin.sum_univ_three,xi_base,zero_mul,zero_add] at ht
  rw [← map_mul,← map_mul,← map_add,ht,map_zero]

theorem E_minor :
    Close (w+1) (variation P e D 1 * (C (leadD P D 2) * eSum P e z σ D))
      (-(C (xi P e σ D 1) * (plusSum P e D * pairedDiff D (deriv z) 2))) := by
  have hh := dvd_mul_of_dvd_right T.against_E.three (C (leadD P D 2) * C (xi P e σ D 1))
  rw [variation_base,zero_mul,zero_add] at hh
  rw [Close,eSum,plusSum,Fin.sum_univ_three,Fin.sum_univ_three,xi_base,map_zero,
    zero_mul,zero_add,variation_base,mul_zero,zero_add]
  refine hh.trans (dvd_of_eq ?_)
  linear_combination -(variation P e D 1 * pairedDiff D (deriv z) 2) * T.ortho_two

theorem E_minor_low : X^(e+σ) ∣ C (leadD P D 2) * eSum P e z σ D := by
  apply peel_order (T.S_low 1) (T.xi_ne (by decide : (1:Fin 3) ≠ 0))
  have hh := T.crit_order
  rw [show σ+(e+σ)=w by omega]
  apply (T.E_minor.mono (Nat.le_succ _)).dvd
  rw [dvd_neg]
  apply dvd_mul_of_dvd_right
  rw [show w=2*σ+e by omega]
  exact x_order T.plus_low (T.D_low 2)

theorem negative : (eSum P e z σ D).coeff (e+σ) = -read z G := by
  have he := T.E_minor.coeff (Nat.lt_succ_self _)
  have ht := T.crit_order
  rw [show w=σ+(e+σ) by omega,coeff_cross (T.S_low _) T.E_minor_low,
    coeff_C_mul,coeff_neg,coeff_C_mul,show σ+(e+σ)=2*σ+e by omega,
    coeff_cross T.plus_low (T.D_low _),T.plus_coeff,T.D_lead] at he
  apply mul_left_cancel₀ (T.D_ne 2)
  apply mul_left_cancel₀ (T.xi_ne (by decide : (1:Fin 3) ≠ 0))
  change xi P e σ D 1 * _ = _ at he
  rw [he]
  ring

end TripleFrame

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem mixed_change (hi : i ∈ Icc r a) (ha : σ+r+i = a) (k : Fin 3) :
    Disjoint.mix r i (D.left k) = Disjoint.mix r i (D.left 0) +
      C (if i=r then (2:ℚ[X]) else 1)*(X^σ * C (xi P e σ D k)) := by
  have hl := T.index.left_all
  have hs := T.first.high
  have hm := T.mixed_close (hl 0) (hl k) T.band.mem hi (by omega : σ ≤ e)
    (T.first.before _ (hl 0) _ (hl k))
  have hx := q.maximal _ (hl 0)
  have hy := q.maximal _ (hl k)
  have hv := mem_Icc.mp hi
  have hn := T.band.big
  let b : ℚ[X] := if i=r then 2 else 1
  have he : (Disjoint.mix r i (D.left k)-Disjoint.mix r i (D.left 0)).coeff σ =
      b * xi P e σ D k := by
    rw [mix_edge hx hy (by omega) (by omega) T.first.pos ha hm,(T.leading_B k).2]
    unfold b
    rcases hv.1.eq_or_lt with rfl|ht
    · rw [ite_eq_left rfl,(T.leading_B k).2,two_mul]
    rw [ite_eq_right ht.ne',X_pow_dvd_iff.mp (T.middle_all (hl 0) (hl k) ht hv.2) _ (by omega),
      zero_add,one_mul]
  have hd : (Disjoint.mix r i (D.left k)-Disjoint.mix r i (D.left 0)).natDegree < σ+1 :=
    (natDegree_sub_le ..).trans_lt (max_lt ((mix_bound hy _ _).trans_lt (by omega))
      ((mix_bound hx _ _).trans_lt (by omega)))
  have hh := (at_head hm he).full hd ((natDegree_C_mul_X_pow_le ..).trans_lt (Nat.lt_succ_self _))
  rw [map_mul,mul_right_comm] at hh
  rw [show Disjoint.mix r i (D.left k) = _ from sub_eq_iff_eq_add.mp hh]
  ring

theorem mixed_test (hi : i ∈ Icc r a) (ha : σ+r+i=a) :
    (bracket l h (fun x => Disjoint.mix r i x * deriv z x)).coeff w =
      (if i=r then (2:ℚ[X]) else 1) * (-read z G) := by
  let H := C (if i=r then (2:ℚ[X]) else 1)
  have he : bracket l h (fun x => Disjoint.mix r i x * deriv z x) =
      Disjoint.mix r i (D.left 0)*bracket l h (deriv z) + H*(X^σ*eSum P e z σ D) := by
    rw [paired_equal (T.mixed_paired T.band.mem hi),← paired_sum D,eSum,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [leftVals,T.mixed_change hi ha k];unfold H;ring
  rw [he,coeff_add,X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (T.row.force_slope T.band.prev)
    (Disjoint.mix r i (D.left 0))) w (by omega),zero_add]
  unfold H
  rw [coeff_C_mul,show w=e+σ+σ by have := T.crit_order;omega,coeff_X_pow_mul,T.negative]

theorem no_shift : read z (N 0) ≠ 0 := by
  intro hz
  have hv := T.on_room T.row T.first hz
  let i := a-(σ+r)
  have hi : i ∈ Icc r a := mem_Icc.mpr ⟨by unfold i;omega,by unfold i;omega⟩
  have hh := (T.row.force_three T.band.mem hi).2
  rw [T.mixed_test hi (by unfold i;omega),(T.row.shifted hz).1] at hh
  apply T.row.ne
  by_cases he : i=r
  · rw [ite_eq_left he,ite_eq_left ⟨rfl,he⟩] at hh
    exact (mul_eq_zero.mp (show (4:ℚ[X])*read z G=0 by linear_combination -hh)).resolve_left
      (by norm_num)
  rw [ite_eq_right he,ite_eq_right (by simp [he]),one_mul,neg_eq_zero] at hh
  exact hh

theorem critroom : 2*σ<e ∧ 4*k+e+s+1 ≤ a+2*σ ∧ e+σ+2 ≤ P.d ∧ 2*(k+e+σ)<a := by
  have hd := T.depth_room
  have hn := T.short_new
  have hh := T.lone_room T.no_shift
  have hk := T.trail.small
  exact ⟨hn,hh,hd,by omega⟩

end TripleFrame

end StanleyM3.Three
