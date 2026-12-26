module
public import StanleyM3.Cross.Keys

/-! Normalize any two paired differences together. All coordinates carry
the same reduced ratio, and both primitive labels have key ±1. -/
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

def changeZ (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :=
  entries false (y i) n - entries false (x i) n

def sumZ (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :=
  entries false (x i) n + entries false (y i) n

theorem embed_change (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :
    embed (changeZ x y i n) = layer (minusP x y i) n := by
  rw [changeZ,map_sub,minusP,layer_sub,← plain,← plain];rfl

theorem embed_sum (x y : Fin m → RTree) (i : Fin m) (n : ℕ) :
    embed (sumZ x y i n) = layer (plusP x y i) n := by
  rw [sumZ,map_add,plusP,Connected.layer_add,← plain,← plain];rfl

theorem same_weight {C E : R} (hc : Pure H C) (he : Pure H E) (h : A*C=B*E) (n : ℕ) :
    layer A n*C = layer B n*E := by
  have hv := congrArg (fun f => layer f (n+H)) h
  rwa [split_pure hc,split_pure he,ite_eq_left (Nat.le_add_left ..),
    ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel] at hv

theorem pure_difference (ha : Pure n A) (hb : Pure n B) : Pure n (A-B) := by
  rw [Pure,map_sub,ha,hb,map_sub,sub_mul]

variable (q : Axes j k H x y D G)
include q

theorem Axes.separated (hm : 3 ≤ m) (b : Fin m) : y b ≠ x b := by
  intro he
  have hh (i : Fin m) : y i = x i := by
    apply P_injective
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (q.dnonzero b)
    rw [← minusP,q.diff,minusP,he,sub_self,zero_mul,zero_mul]
  have hs (u i t : Fin m) :
      ((x u).P-(x i).P)*(G u-G t) = ((x u).P-(x t).P)*(G u-G i) := by
    have hv := q.sums u i t
    simp only [plusP,hh] at hv
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    linear_combination hv
  have hi : Function.Injective x := by
    intro i u hx
    by_contra hn
    apply q.varies
    have h₀ (t : Fin m) : x t=x u := by
      have hv := hs u t i
      rw [hx,sub_self,zero_mul] at hv
      exact P_injective (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right
        (sub_ne_zero.mpr (q.distinct.ne (Ne.symm hn))))).symm
    exact ⟨x u,h₀,fun t => (hh t).trans (h₀ t)⟩
  let r : Fin m := ⟨0,by omega⟩
  let s : Fin m := ⟨1,by omega⟩
  let t : Fin m := ⟨2,by omega⟩
  have hrs : r ≠ s := by simp [r,s]
  have hrt : r ≠ t := by simp [r,t]
  have hst : s ≠ t := by simp [s,t]
  exact plain_clash (q.left r) (q.left s) (q.left t)
    (hi.ne hrs) (hi.ne hrt) (hi.ne hst) (sub_ne_zero.mpr (q.distinct.ne hrt))
    (pure_difference (q.gpure r) (q.gpure t)) (pure_difference (q.gpure r) (q.gpure s))
    (by rw [hs];exact Agree.refl _ _)

theorem Axes.delta_Z (b i : Fin m) (n : ℕ) :
    embed (changeZ x y i n)*D b = embed (changeZ x y b n)*D i := by
  rw [embed_change,embed_change]
  exact same_weight (q.dpure b) (q.dpure i) (q.diff b i) _

theorem Axes.normalize (hm : 3 ≤ m) (i t : Fin m) :
    ∃ A B : Z, IsRelPrime A B ∧ embed A*D t=embed B*D i ∧
      (key A=1 ∨ key A= -1) ∧ (key B=1 ∨ key B= -1) := by
  obtain ⟨n,_,_,hd⟩ := distinguish false (q.separated hm i)
    ((q.right i).trans (q.left i).symm)
  have hh : changeZ x y i n ≠ 0 := sub_ne_zero.mpr hd
  obtain ⟨A,B,C,hAB,hA,hB⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ hh (changeZ x y t n)
  have hC := (map_ne_zero_iff embed injective).mpr (left_ne_zero_of_mul (hA.trans_ne hh))
  have he : embed A*D t=embed B*D i := by
    apply mul_left_cancel₀ hC
    rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,hA,hB,q.delta_Z]
  have hl (r : ℕ) : A ∣ changeZ x y i r ∧ B ∣ changeZ x y t r := by
    have h₀ : A * changeZ x y t r = B * changeZ x y i r := by
      apply injective
      apply mul_right_cancel₀ (q.dnonzero i)
      rw [map_mul,map_mul,mul_assoc,mul_assoc,q.delta_Z i t r,
        mul_left_comm,he]
      ring
    exact ⟨(labels hAB h₀).1,(labels hAB h₀).2.1⟩
  exact ⟨A,B,hAB,he,key_unit (q.separated hm i) ((q.right i).trans (q.left i).symm)
    (v:=false) (fun r _ _ => (hl r).1),key_unit (q.separated hm t)
    ((q.right t).trans (q.left t).symm) (v:=false) (fun r _ _ => (hl r).2)⟩

end StanleyM3.Cross
