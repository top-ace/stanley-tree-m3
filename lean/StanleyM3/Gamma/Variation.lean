module
public import StanleyM3.Gamma.Access
public import StanleyM3.Pairing.OrthWeights
@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f f' u' : RTree → R} {ι : Type} [DecidableEq ι]

theorem lin_one {T : Finset ι} (A B : ι → R) :
    (∏ i ∈ T, (C (A i)+X*C (B i))).coeff 1 =
      ∑ i ∈ T, B i * ∏ j ∈ T.erase i, A j := by
  have he (T : Finset ι) :
      (∏ i ∈ T, (C (A i)+X*C (B i))).coeff 0 = ∏ j ∈ T, A j := by
    rw [at_zero_prod]
    exact prod_congr rfl fun i _ => by rw [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
  induction T using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert b T hb ih =>
    rw [prod_insert hb,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul,he,ih,
      sum_insert hb,erase_insert hb,mul_sum,add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hb).symm,prod_insert
      (show b ∉ T.erase i from fun h => hb (mem_of_mem_erase h))]
    ring

def markOne (l h : Multiset RTree) (f u : RTree → R) :=
  (linProd f u l-linProd f u h).coeff 1

theorem markOne_sum (p : Matching g x y) (f u : RTree → R) :
    markOne l h f u = ∑ i, (u (x i)*(∏ j ∈ univ.erase i, f (x j)) -
      u (y i)*(∏ j ∈ univ.erase i, f (y j))) := by
  rw [markOne,coeff_sub,linProd,linProd,list_prod p.left,list_prod p.right,
    lin_one (fun i => f (x i)) (fun i => u (x i)),lin_one (fun i => f (y i)) (fun i => u (y i)),sum_sub_distrib]

theorem markOne_add (p : Matching g x y) (h₁ : ∀ z ∈ l+h, f' z = A + u' z) :
    markOne l h f f' = A*(sel f l (m-1)-sel f h (m-1)) + markOne l h f u' := by
  have he : markOne l h f (fun _ => A) = A*(sel f l (m-1)-sel f h (m-1)) := by
    rw [markOne,coeff_sub,lin_constant _ (by rw [g.lenL];have := g.three;omega),
      lin_constant _ (by rw [g.lenR];have := g.three;omega),g.lenL,g.lenR,pow_one,mul_sub]
  rw [← he,markOne_sum p,markOne_sum p,markOne_sum p,← sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h₁ _ (p.inL i),h₁ _ (p.inR i)];ring

omit [DecidableEq ι] in
theorem prod_low {T : Finset ι} {F : ι → R} (h : ∀ i ∈ T, Agree k (F i) 0) :
    Agree (T.card*k) (∏ i ∈ T, F i) 0 :=
  (finite_weight (A:=fun i => layer (F i) k) (fun i hi => ⟨h i hi,rfl⟩)).low

theorem prod_diff {T : Finset ι} {F G : ι → R} (ht : T.Nonempty)
    (h₁ : ∀ i ∈ T, Agree k (F i) 0) (h₂ : ∀ i ∈ T, Agree k (G i) 0)
    (hd : ∀ i ∈ T, Agree q (F i) (G i)) :
    Agree (q+(T.card-1)*k) (∏ i ∈ T, F i) (∏ i ∈ T, G i) := by
  induction T using Finset.induction_on with
  | empty => simp at ht
  | @insert b T hb ih =>
    rw [prod_insert hb,prod_insert hb,card_insert_of_notMem hb,Nat.add_sub_cancel]
    have h₀ := hd b (by simp)
    have hs := prod_low (T:=T) (F:=F) (fun i hi => h₁ i (by simp [hi]))
    rw [mul_comm (F b),mul_comm (G b)]
    have e := mul_vanish hs h₀
    rw [add_comm] at e
    apply e.trans
    by_cases h : T.Nonempty
    · have hh := ih h (fun i hi => h₁ i (by simp [hi])) (fun i hi => h₂ i (by simp [hi]))
        (fun i hi => hd i (by simp [hi]))
      rw [mul_comm _ (G b),mul_comm (∏ i ∈ T, G i)]
      refine (mul_vanish (h₂ b (by simp)) hh).mono ?_
      have := Finset.card_pos.mpr h
      rw [Nat.sub_mul,one_mul];omega
    rw [Finset.not_nonempty_iff_eq_empty.mp h,prod_empty,prod_empty];exact Agree.refl _ _

end StanleyM3.Gamma
