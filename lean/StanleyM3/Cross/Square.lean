module
public import StanleyM3.Cross.Odd

/-! Opposite coordinates in a square. The key-zero choice between
A+B and A−B would divide both crossed differences up to a factor four. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
open HFT.IntegralTree (Z key embed injective)
open HFT.Profiles (entries distinguish entries_pure labels)
variable {D G : Fin m → R}

theorem double_dvd {A B C D : Z} (h : IsRelPrime A B)
    (he : C*(A-B) + D*(A+B) = 0) : A+B ∣ 2*C := by
  have hp : IsRelPrime (A+B) A := fun _ hd ha => h ha ((dvd_add_right ha).mp hd)
  apply hp.dvd_of_dvd_mul_left
  refine ⟨C-D,?_⟩
  linear_combination he

variable (q : Axes j k H x y D G)
include q

theorem Axes.sum_coordinate (i t u : Fin m) (n : ℕ) :
    embed (sumZ x y i n-sumZ x y t n) * (G i-G u) =
      embed (sumZ x y i n-sumZ x y u n) * (G i-G t) := by
  rw [map_sub,map_sub,embed_sum,embed_sum,embed_sum,← layer_sub,← layer_sub]
  exact same_weight (pure_difference (q.gpure i) (q.gpure u))
    (pure_difference (q.gpure i) (q.gpure t)) (q.sums i t u) _

theorem Axes.square_side {i t u : Fin m} {A B : Z}
    (hi : i ≠ t) (h : IsRelPrime A B) (hab : embed A*D t=embed B*D i)
    (he : (G i-G t)*(D i-D t) + (G i-G u)*(D i+D t)=0) (n : ℕ) :
    A+B ∣ 2*(sumZ x y i n-sumZ x y t n) := by
  apply double_dvd (D:=sumZ x y i n - sumZ x y u n) h
  apply injective
  simp only [map_add,map_mul,map_sub,map_zero]
  apply mul_right_cancel₀ (q.dnonzero i)
  apply mul_right_cancel₀ (sub_ne_zero.mpr (q.distinct.ne hi))
  have hp := q.sum_coordinate i t u n
  rw [map_sub,map_sub] at hp
  let C := embed (sumZ x y i n)-embed (sumZ x y t n)
  let E := embed (sumZ x y i n)-embed (sumZ x y u n)
  change (C*(embed A-embed B) + E*(embed A+embed B))*D i*(G i-G t)=_
  change C*(G i-G u) = E*(G i-G t) at hp
  linear_combination C * embed A * he + (C-E)*(G i-G t)*hab - embed A*(D i+D t)*hp

theorem Axes.no_adjacent (hm : 3 ≤ m) {i t u : Fin m} {A B : Z}
    (hi : i ≠ t) (h : IsRelPrime A B) (hab : embed A*D t=embed B*D i)
    (he : (G i-G t)*(D i-D t) + (G i-G u)*(D i+D t)=0)
    (hk : key (A+B)=0) (hn : D i+D t ≠ 0) : False := by
  have h₀ (n) := q.square_side hi h hab he n
  have h₁ (n) : A+B ∣ 2*(changeZ x y i n + changeZ x y t n) := by
    obtain ⟨U,hU,hU'⟩ := q.labels h hab n
    rw [hU,hU',← add_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₂ : y i = x t := by
    by_contra heq
    apply key_scaled (N:=4) (by norm_num) heq ((q.right i).trans (q.left t).symm) _ hk
    intro n
    convert dvd_add (h₀ n) (h₁ n) using 1
    unfold sumZ changeZ
    push_cast
    ring
  have h₃ : x i = y t := by
    by_contra heq
    apply key_scaled (N:=4) (by norm_num) heq ((q.left i).trans (q.right t).symm) _ hk
    intro n
    convert dvd_sub (h₀ n) (h₁ n) using 1
    unfold sumZ changeZ
    push_cast
    ring
  have hm' := q.diff t i
  rw [minusP,minusP,← h₂,← h₃] at hm'
  apply mul_ne_zero (sub_ne_zero.mpr (P_injective.ne (q.separated hm i))) hn
  linear_combination hm'

theorem Axes.no_square (hm : 3 ≤ m) {i t u : Fin m}
    (hi : i ≠ t) (hi' : i ≠ u) (ho : D u = -D t)
    (he : (G i-G t)*(D i-D t) + (G i-G u)*(D i+D t)=0) : False := by
  have h₀ : D i+D t ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at he
    have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (q.distinct.ne hi)))
    apply mul_ne_zero (show (2:R) ≠ 0 by norm_num) (q.dnonzero t)
    linear_combination e - h₁
  have h₁ : D i+D u ≠ 0 := by
    rw [ho,← sub_eq_add_neg]
    intro e
    rw [e,mul_zero,zero_add] at he
    exact mul_ne_zero (sub_ne_zero.mpr (q.distinct.ne hi')) h₀ he
  obtain ⟨A,B,h,hab,hA,hB⟩ := q.normalize hm i t
  by_cases hk : key (A+B)=0
  · exact q.no_adjacent hm hi h hab he hk h₀
  rw [map_add] at hk
  apply q.no_adjacent (A:=A) (B:= -B) (u:=t) hm hi' _ _ _ _ h₁
  · exact fun _ h₁ h₂ => h h₁ (dvd_neg.mp h₂)
  · rw [ho,map_neg,mul_neg,neg_mul,hab]
  · rw [ho,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
    exact he
  rw [map_add,map_neg];omega

end StanleyM3.Cross
