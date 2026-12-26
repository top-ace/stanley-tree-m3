module
public import StanleyM3.Cross.BandDegree

/-! Differentiate an indexed product at a chosen genuine root. If the
direction fixes that root, the only remaining terms come from opposite rows. -/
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

open Pairing (CostLow Op)
variable {D : Op} {p' : ℕ}

theorem Action.prod {ι : Type} [DecidableEq ι] (hD : Action a r D)
    (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s,f i) = ∑ i ∈ s,D (f i) * ∏ j ∈ s.erase i,f j := by
  induction s using Finset.induction_on with
  | empty => simp [hD.one]
  | @insert i s hi ih =>
    rw [prod_insert hi,hD.leibniz,ih,sum_insert hi,erase_insert hi,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have he : i ≠ j := by rintro rfl;contradiction
    rw [erase_insert_of_ne he,prod_insert (by simp [hi])]
    ring

theorem forest_list (S : Finset (Fin m)) (x : Fin m → RTree) :
    forest (S.val.map x) = ∏ i ∈ S,(x i).Q := by rw [forest,Multiset.map_map];rfl

theorem Action.of_forest (hD : Action a r D) (hx : univ.val.map x=l) :
    D (forest l) = ∑ i,D (x i).Q * ∏ j ∈ univ.erase i,(x j).Q := by
  rw [← hx,forest_list,hD.prod]

theorem attach_at {z : RTree} (hx : z.order = a) (B : R) :
    subst a (-B) z.Q = tailQ z-B := by
  rw [← mark_eval,marked_Q hx,eval_add,eval_X,eval_C,sub_eq_add_neg,add_comm]

theorem Action.at_anchor (hD : Action a r D) (p₀ : Aligned k l h x y)
    (hx : ∀ i,(x i).order=a) (hy : ∀ i,(y i).order=a) (hb : D (x b).Q=0)
    (ht : ∀ i,pderiv a (D (y i).Q)=0) :
    subst a (-tailQ (x b)) (D (core l h)) =
      -(∑ i,D (y i).Q * ∏ j ∈ univ.erase i, (tailQ (y j)-tailQ (x b))) := by
  have he : subst a (-tailQ (x b)) (D (forest l)) = 0 := by
    rw [hD.of_forest p₀.left,map_sum]
    apply sum_eq_zero
    intro i _
    by_cases hi : i=b
    · rw [hi,hb,zero_mul,map_zero]
    rw [map_mul,map_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩ :
      b ∈ univ.erase i) (by rw [attach_at (hx b),sub_self]),mul_zero]
  rw [core,map_sub,map_sub,he,zero_sub,hD.of_forest p₀.right,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_prod,HighCol.fixed (ht i)]
  congr 1
  exact prod_congr rfl fun j _ => attach_at (hy j) _

theorem cost_sum {ι : Type} {S : Finset ι} {f : ι → R} {d : ℕ → ℕ}
    (h₀ : ∀ i ∈ S, CostLow d n (f i)) : CostLow d n (∑ i ∈ S,f i) := by
  rw [CostLow,map_sum]
  exact dvd_sum h₀

theorem cost_prod {ι : Type} {S : Finset ι} {f : ι → R} {d : ℕ → ℕ} {v : ι → ℕ}
    (h₀ : ∀ i ∈ S, CostLow d (v i) (f i)) :
    CostLow d (∑ i ∈ S,v i) (∏ i ∈ S,f i) := by
  rw [CostLow,map_prod,← prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ h₀

theorem cost_inactive (hx : pderiv a F=0) (hz : pderiv (a-k) F=0) (hh : Agree n F 0) :
    CostLow (freePrice a k) n F := by
  rw [CostLow,freePrice,price_inactive hx hz]
  simpa only [sub_zero] using agree_iff.mp hh

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem Opening.node_rank (b i : Fin m) :
    rank k (x b) (y i) = if i=b then orders x y b else heights k x b i := by
  by_cases he : i=b
  · subst i;rw [rank,ite_eq_left (q.paired.same b),ite_eq_left rfl];rfl
  rw [rank,ite_eq_right (q.paired.off he),ite_eq_right he,q.paired.contact];rfl

theorem Opening.free_factor (b i : Fin m) :
    CostLow (freePrice a k) (rank k (x b) (y i)) (tailQ (y i)-tailQ (x b)) := by
  rw [CostLow,freePrice,← rate_price (show HFT.cut a (tailQ (y i)-tailQ (x b)) =
    tailQ (y i)-tailQ (x b) by rw [map_sub,cut_tail (q.right_order i),cut_tail (q.left_order b)]),
    map_sub]
  exact (q.factor (q.paired.mem_left b) (q.paired.mem_right i)).dvd

theorem Opening.anchor (hD : Action a (a-k) D) (hb : D (x b).Q=0)
    (hf : ∀ i,pderiv a (D (y i).Q)=0 ∧ pderiv (a-k) (D (y i).Q)=0)
    (hd : ∀ i,Agree (n+rank k (x b) (y i)-w) (D (y i).Q) 0) :
    CostLow (freePrice a k) n (subst a (-tailQ (x b)) (D (core l h))) := by
  rw [hD.at_anchor q.paired q.left_order q.right_order hb (fun i => (hf i).1),
    neg_eq_zero_sub]
  apply (low_zero _ _).sub
  apply cost_sum
  intro i _
  have h₁ := cost_inactive (hf i).1 (hf i).2 (hd i)
  have h₂ := cost_prod (S:=univ.erase i) (v:=fun j => rank k (x b) (y j))
    (f:=fun j => tailQ (y j)-tailQ (x b)) (fun j _ => q.free_factor b j)
  have he := row_weight q.toMixed q.paired q.account' b
  rw [← sum_erase_add _ _ (mem_univ i)] at he
  exact (h₁.mul h₂).mono (by omega)

end StanleyM3.Cross
