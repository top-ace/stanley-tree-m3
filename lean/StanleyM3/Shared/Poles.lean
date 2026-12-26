module
public import StanleyM3.Shared.Dilation

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

namespace Data
variable (g : Data a m s k l h u) (φ : Z →+* K)

/-- Coefficient of the pole of order d in the row over b. -/
def pole (n d : ℕ) (b : K) :=
  if d ≤ g.count φ b then (g.row φ n b).coeff (g.count φ b-d) else 0

def cofac (d : ℕ) (b : K) := factor b^(g.count φ b-d) *
    ∏ c ∈ (g.colors φ).erase b, factor c ^ g.count φ c

def baseProd := ∏ c ∈ g.colors φ, factor c ^ g.count φ c

theorem base_unit : (g.baseProd φ).coeff 0 = 1 := by
  rw [baseProd,at_zero_prod]
  apply Finset.prod_eq_one
  intro b _
  rw [← constantCoeff_apply,map_pow,constantCoeff_apply,factor,coeff_add,coeff_X_mul_zero,
    coeff_one,ite_eq_left rfl,add_zero,one_pow]

theorem cofac_mul {b : K} (hb : b ∈ g.colors φ) (hd : d ≤ g.count φ b) :
    g.cofac φ d b * factor b ^ d = g.baseProd φ := by
  rw [cofac,mul_right_comm,← pow_add,Nat.sub_add_cancel hd,baseProd]
  exact Finset.mul_prod_erase _ (fun c => factor c ^ g.count φ c) hb

theorem count_le {b : K} (hb : b ∈ g.colors φ) : g.count φ b ≤ m :=
  (Finset.single_le_sum (f:=g.count φ) (fun _ _ => Nat.zero_le _) hb).trans_eq (g.count_total φ)

theorem pole_pos {b : K} (hn : g.pole φ n d b ≠ 0) : 0 < d ∧ d ≤ g.count φ b := by
  rw [pole] at hn
  split at hn
  · next h =>
      exact ⟨Nat.pos_of_ne_zero fun he => hn (g.row_small _ _ (by omega)),h⟩
  contradiction

theorem dilate_other {b : K} (hb : b ∈ g.colors φ) :
    ∏ c ∈ (g.colors φ).erase b, dilate (line c)^g.count φ c =
      C (∏ c ∈ (g.colors φ).erase b, factor c ^ g.count φ c) * X^(m-g.count φ b) := by
  have hs : ∑ c ∈ (g.colors φ).erase b, g.count φ c = m-g.count φ b :=
    Nat.eq_sub_of_add_eq ((Finset.sum_erase_add _ _ hb).trans (g.count_total φ))
  simp only [dilate_line,mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod,
    Finset.prod_pow_eq_pow_sum,hs]

theorem pole_term (n : ℕ) {b : K} (hb : b ∈ g.colors φ) (hd : d ≤ m) :
    (dilate (along b (g.row φ n b) * ∏ c ∈ (g.colors φ).erase b, line c ^ g.count φ c)).coeff
      (m-d) = C (g.pole φ n d b) * g.cofac φ d b := by
  rw [map_mul,map_prod]
  simp only [map_pow]
  rw [g.dilate_other φ hb,← mul_assoc,coeff_mul_X_pow',pole]
  have hh := g.count_le φ hb
  by_cases h : d ≤ g.count φ b
  · rw [ite_eq_left h,ite_eq_left (by omega),show m-d-(m-g.count φ b)=g.count φ b-d by omega,
      coeff_mul_C,dilate_along,cofac,mul_assoc]
  rw [ite_eq_right h,ite_eq_right (by omega),map_zero,zero_mul]

end Data

theorem First.dilated (w : First g φ n) (hd : d ≤ m) :
    (dilate ((grid φ g.beta l h).coeff n)).coeff (m-d) =
    ∑ b ∈ g.colors φ, C (g.pole φ n d b) * g.cofac φ d b := by
  rw [w.product.2,map_sum,finsetSum_coeff]
  exact Finset.sum_congr rfl fun _ hb => g.pole_term φ n hb hd

end StanleyM3.Shared
