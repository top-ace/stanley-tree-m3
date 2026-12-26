module
public import StanleyM3.Pairing.Labels

/-! Leading layers, allowing the prescribed leading coefficient to be
zero. These product rules apply to multisets and to selections of a
specified number of marked branches. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g f' g' : RTree → R}

structure WeightAt (F : R) (n : ℕ) (A : R) : Prop where
  low : Agree n F 0
  value : layer F n = A

theorem WeightAt.mul (h : WeightAt F n A) (g : WeightAt G j B) :
    WeightAt (F*G) (n+j) (A*B) :=
  ⟨h.low.vanish_mul g.low,by rw [leading_product h.low g.low,h.value,g.value]⟩

theorem WeightAt.add (h : WeightAt F n A) (g : WeightAt G n B) :
    WeightAt (F+G) n (A+B) :=
  ⟨h.low.vanish_add g.low,by rw [Connected.layer_add,h.value,g.value]⟩

theorem WeightAt.sub (h : WeightAt F n A) (g : WeightAt G n B) :
    WeightAt (F-G) n (A-B) :=
  ⟨by simpa using h.low.sub g.low,by rw [StanleyM3.Path.layer_sub,h.value,g.value]⟩

theorem WeightAt.zero (n : ℕ) : WeightAt 0 n 0 :=
  ⟨Agree.refl _ _,by simp [layer]⟩

theorem WeightAt.start (F : R) : WeightAt F 0 (layer F 0) :=
  ⟨fun _ hi => by omega,rfl⟩

theorem weight_pure (h : Pure n F) : WeightAt F n F :=
  ⟨agree_zero.mpr fun _ hi => layer_pure_zero h hi.ne,layer_pure_eq h⟩

theorem weight_product (hf : ∀ x ∈ l, WeightAt (f x) i (f' x)) :
    WeightAt (product f l) (l.card*i) (product f' l) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero,zero_mul]
    simp only [product,Multiset.map_zero,Multiset.prod_zero]
    exact ⟨fun _ hi => by omega,by simp [layer]⟩
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm]
    simpa only [product,Multiset.map_cons,Multiset.prod_cons] using
      (hf x (by simp)).mul (ih (fun y hy => hf y (Multiset.mem_cons_of_mem hy)))

theorem lin_leading (hg : ∀ x ∈ l, WeightAt (g x) i (g' x))
    (hf : ∀ x ∈ l, WeightAt (f x) j (f' x)) (n : ℕ) :
    WeightAt ((linProd g f l).coeff n) ((l.card-n)*i+n*j) ((linProd g' f' l).coeff n) := by
  induction l using Multiset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero =>
      rw [lin_zero,lin_zero,Nat.zero_mul j,add_zero,Nat.sub_zero]
      exact weight_product hg
    | succ n =>
      rw [linProd,linProd,Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero,
        Multiset.prod_zero,coeff_one,ite_eq_right (by omega)]
      exact WeightAt.zero _
  | @cons z l ih =>
    cases n with
    | zero =>
      rw [lin_zero,lin_zero,Nat.sub_zero,zero_mul,add_zero]
      exact weight_product hg
    | succ n =>
      have hh := ih (fun y hy => hg y (Multiset.mem_cons_of_mem hy))
        (fun y hy => hf y (Multiset.mem_cons_of_mem hy))
      rw [lin_coeff,lin_coeff]
      apply WeightAt.add
      · by_cases hn : n+1 ≤ l.card
        · have ht := (hg z (by simp)).mul (hh (n+1))
          rw [Multiset.card_cons,Nat.succ_sub_succ_eq_sub,
            show l.card-n = (l.card-(n+1))+1 by omega,Nat.succ_mul]
          convert ht using 1
          omega
        rw [coeff_eq_zero_of_natDegree_lt ((lin_degree g f l).trans_lt (not_le.mp hn)),
          coeff_eq_zero_of_natDegree_lt ((lin_degree g' f' l).trans_lt (not_le.mp hn)),
          mul_zero,mul_zero]
        exact WeightAt.zero _
      · rw [Multiset.card_cons,Nat.succ_sub_succ_eq_sub,Nat.succ_mul]
        convert (hf z (by simp)).mul (hh n) using 1
        omega

theorem layer_mul_zero_index (F G : R) : layer (F*G) 0 = layer F 0 * layer G 0 :=
  ((WeightAt.start F).mul (WeightAt.start G)).value

theorem layer_pow_zero_index (F : R) (n : ℕ) : layer (F^n) 0 = (layer F 0)^n := by
  induction n with
  | zero => simp [layer]
  | succ n ih => rw [pow_succ,layer_mul_zero_index,ih,pow_succ]

theorem leading_eval {P : R[X]} (hh : ∀ i, Agree n (P.coeff i) 0)
    (h : layer A 0 = layer B 0) : layer (P.eval A) n = layer (P.eval B) n := by
  rw [eval_eq_sum_range,eval_eq_sum_range,layer_sum,layer_sum]
  apply Finset.sum_congr rfl
  intro i _
  have f : WeightAt (P.coeff i) n (layer (P.coeff i) n) := ⟨hh i,rfl⟩
  rw [show layer _ n = _ from (f.mul (WeightAt.start (A^i))).value,
    show layer (P.coeff i * B^i) n = _ from (f.mul (WeightAt.start (B^i))).value,
    layer_pow_zero_index,layer_pow_zero_index,h]

end StanleyM3.Pairing

