module
public import StanleyM3.Gamma.UpperTypes

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {ι : Type} {T' : Finset ι} {U V B' : ι → R}

theorem raise_product (h₁ : ∀ i ∈ T', Agree k (U i) 0) (h₂ : ∀ i ∈ T', Agree k (V i) 0)
    (hd : ∀ i ∈ T', Agree (q+k) (U i) (V i)) :
    Agree (T'.card*k+q) (∏ i ∈ T', U i) (∏ i ∈ T', V i) := by
  by_cases he : T'.Nonempty
  · have ht := prod_diff he h₁ h₂ hd
    refine ht.mono ?_
    have := card_pos.mpr he
    rw [Nat.sub_mul,one_mul];omega
  rw [not_nonempty_iff_eq_empty.mp he,prod_empty,prod_empty];exact Agree.refl _ _

theorem gain_product
    (h₁ : ∀ i ∈ T', Agree k (U i) 0) (h₂ : ∀ i ∈ T', Agree k (V i) 0)
    (hd : ∀ i ∈ T', Agree (q+k) (U i) (V i)) (hb : ∀ i ∈ T', Agree (j+k) (B' i) 0) :
    Agree (T'.card*k+q+j) ((∏ i ∈ T', (U i+B' i))-(∏ i ∈ T', (V i+B' i)))
      ((∏ i ∈ T', U i)-(∏ i ∈ T', V i)) := by
  classical
  induction T' using Finset.induction_on with
  | empty => simp only [prod_empty];exact Agree.refl _ _
  | @insert t T ht ih =>
    have hl (i) (hi : i ∈ T) := h₁ i (by simp [hi])
    have hr (i) (hi : i ∈ T) := h₂ i (by simp [hi])
    have ha (i) (hi : i ∈ T) := hd i (by simp [hi])
    have hc (i) (hi : i ∈ T) := hb i (by simp [hi])
    have hp (i) (hi : i ∈ T) := (hc i hi).mono (Nat.le_add_left k j)
    have hv := raise_product (U:=fun i => U i+B' i) (V:=fun i => V i+B' i)
      (fun i hi => (hl i hi).vanish_add (hp i hi))
      (fun i hi => (hr i hi).vanish_add (hp i hi))
      (fun i hi => (ha i hi).add (Agree.refl _ _))
    have hu := raise_product (U:=fun i => U i+B' i) (V:=U)
      (fun i hi => (hl i hi).vanish_add (hp i hi)) hl
      (fun i hi => by rw [← agree_sub,add_sub_cancel_left];exact hc i hi)
    have hp₁ := (agree_sub.mpr (hd t (by simp))).vanish_mul (agree_sub.mpr hu)
    have hp₂ := (hb t (by simp)).vanish_mul (agree_sub.mpr hv)
    have hp₃ := (h₂ t (by simp)).vanish_mul (agree_sub.mpr (ih hl hr ha hc))
    rw [prod_insert ht,prod_insert ht,prod_insert ht,prod_insert ht,
      card_insert_of_notMem ht,Nat.succ_mul,← agree_sub]
    have J : Agree (T.card*k+k+q+j)
        ((U t-V t)*((∏ i ∈ T, (U i+B' i))-∏ i ∈ T,U i) +
         B' t*((∏ i ∈ T, (U i+B' i))-∏ i ∈ T, (V i+B' i)) +
         V t*(((∏ i ∈ T, (U i+B' i))-∏ i ∈ T, (V i+B' i))-
           ((∏ i ∈ T, U i)-∏ i ∈ T, V i))) 0 :=
      ((hp₁.mono (by omega)).vanish_add (hp₂.mono (by omega))).vanish_add (hp₃.mono (by omega))
    convert J using 1;ring

end StanleyM3.Gamma
