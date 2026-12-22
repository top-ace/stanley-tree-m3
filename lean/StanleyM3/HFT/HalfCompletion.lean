module
public import StanleyM3.HFT.HalfRemainder
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

def mix (u : E) (B N : K[X]) :=
  C u * (C u+B.map (algebraMap K E)) + N.map (algebraMap K E)

theorem split_mix (j : ℕ) (B N : K[X]) (u : E) :
    let b := algebraMap K E (N.coeff j)
    mix u B N = C (u+b) * (B.map (algebraMap K E)+C (u-b)) -
      (rem j B N).map (algebraMap K E) := by
  simp only [mix,rem,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_sub,
    map_add,map_pow]
  ring

theorem trans_product (hu : Transcendental K u) (a b c : K)
    (h : (u+algebraMap K E a)*algebraMap K E b + algebraMap K E c = 0) : c = 0 := by
  by_cases hb : b = 0
  · rw [hb,map_zero,mul_zero,zero_add] at h
    exact (algebraMap K E).injective (h.trans (map_zero _).symm)
  exfalso
  apply hu
  have he : u = algebraMap K E (-c/b-a) := by
    rw [map_sub,map_div₀,map_neg,eq_sub_iff_add_eq,eq_div_iff ((map_ne_zero_iff _
      (algebraMap K E).injective).mpr hb)]
    exact eq_neg_of_add_eq_zero_left h
  rw [he]
  exact isAlgebraic_algebraMap _

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

open Eliminate
variable {B N : (lower π (j-1))[X]}

theorem slope_completion (hj : 0 < j) (hm : B.Monic) (hd : B.natDegree = j) :
    Eliminate.L (2*j) (π ∘ p) (B.map (algebraMap (lower π (j-1)) E)) - π (p j)
      ∈ lower π (j-1) := by
  have he : (B.map (algebraMap (lower π (j-1)) E)).natDegree = j := by rw [natDegree_map,hd]
  rw [L_cut (he.trans_le (by omega : j ≤ 2*j)),he,Eliminate.L,
    Finset.sum_Ico_succ_top hj,coeff_map,show B.coeff j = 1 by simpa only [hd] using hm.coeff_natDegree,
    map_one,mul_one,Function.comp_apply,add_sub_right_comm,add_sub_cancel_right,coeff_map]
  apply sub_mem _ (B.coeff 0).property
  apply sum_mem
  intro k hk
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
  rw [coeff_map]
  exact mul_mem (lower_p π ha (by omega : k ≤ j-1)) (B.coeff k).property

theorem no_constant (hu : Transcendental (lower π (j-1)) (π (p j))) (hj : 0 < j)
    (hm : B.Monic) (hd : B.natDegree = j)
    (he : Eliminate.L (2*j) (π ∘ p) (mix (π (p j)) B N) = 0)
    (hr : (rem j B N).natDegree = 0) : rem j B N = 0 := by
  let H := lower π (j-1)
  let a := N.coeff j
  let b : H := ⟨_,slope_completion hj hm hd⟩
  let c := (rem j B N).coeff 0
  have hh : rem j B N = C c := eq_C_of_natDegree_eq_zero hr
  rw [split_mix j,hh,Polynomial.map_C,L_sub,L_mul,L_add,L_C,L_C] at he
  have hz : c = 0 := by
    apply trans_product hu a (b+a)
    rw [map_add]
    change (π (p j)+algebraMap H E a) * (Eliminate.L (2*j) (π ∘ p) (B.map (algebraMap H E)) -
      π (p j) + algebraMap H E a) + algebraMap H E c = 0
    unfold a c H at *
    linear_combination he
  rw [hh,hz,map_zero]
end StanleyM3.HFT.Half
