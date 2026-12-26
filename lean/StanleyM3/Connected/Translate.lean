module
public import StanleyM3.Connected.Flat
public import StanleyM3.M3.Shift

/-! Recover the low-variable rows from the original columns by the inverse
translation. Its constant at ξ = 0 is zero. Thus the translation does not
change any first possible layer when the mark has positive scale. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (constantCoeff)
variable {a m s r e b k i j : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {P : R[X]} {A : R}

theorem comp_coeff_sum (hd : P.natDegree ≤ m) (Q : R[X]) (i : ℕ) :
    (P.comp Q).coeff i =
      ∑ j ∈ Finset.range (m+1), P.coeff j * (Q^j).coeff i := by
  rw [comp,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd),finsetSum_coeff]
  simp only [coeff_C_mul]

theorem shift_flat (hd : P.natDegree ≤ m) (he : 0 < e) (ha : constantCoeff A = 0)
    (hf : ∀ j ≤ m, Flat r e k (P.coeff j)) (i : ℕ) :
    Flat r e (k+1) ((P.comp (X-C A)).coeff i - P.coeff i) := by
  conv => arg 4; rhs; rw [← show P.comp X = P from comp_X]
  rw [comp_coeff_sum hd,comp_coeff_sum hd,← Finset.sum_sub_distrib]
  apply Flat.sum
  intro j hj
  rw [← mul_sub]
  apply (hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).raise he
  rw [xi_zero,map_sub,← coeff_map,← coeff_map,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_C,ha,map_zero,sub_zero,sub_self,map_zero]

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem row_difference (j : ℕ) :
    Flat r e (rowOrder x h+1) (row r a l h u v j-col a l h u v j) := by
  let A := tailQ x-HFT.cut r (tailQ x)
  let P := M3.mark a (delta l h u v)
  have he : P.comp (X-C A) = P.map (HFT.cut r).toRingHom := by
    have hh : P = (P.map (HFT.cut r).toRingHom).comp (X+C A) :=
      w.prepared.shift w.pair w.member w.sizes.2.1
    conv_lhs => rw [hh,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X]
  have ha : constantCoeff A = 0 := by rw [show A = _ from rfl,map_sub,cut_const,sub_self]
  have hd := shift_flat w.pair.degree w.positive ha (fun _ hj => w.columns hj) j
  change Flat _ _ _ ((P.comp (X-C A)).coeff j - P.coeff j) at hd
  rw [he,coeff_map] at hd
  exact hd

theorem row_flat (j : ℕ) : Flat r e (rowOrder x h) (row r a l h u v j) := by
  by_cases hj : j ≤ m
  · have h := ((w.row_difference j).mono (Nat.le_succ _)).add (w.columns hj)
    rwa [sub_add_cancel] at h
  rw [w.pair.row_over (not_le.mp hj)]
  exact Flat.zero _ _ _

theorem row_value (hb : b ≤ 2) (j : ℕ) :
    (J r e b (row r a l h u v j)).coeff (rowOrder x h) =
      Lmark a r e b (rowOrder x h) l h u v j := by
  have h := (w.row_difference j).coeff_zero hb
  rw [map_sub,coeff_sub,sub_eq_zero] at h
  exact h

end Trial
end StanleyM3.Connected

