module
public import StanleyM3.Gamma.Leading

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (power elem)
variable {f : RTree → R}

theorem zero_selection (hp : 0 < j) (hl : ∀ z ∈ l, Agree 1 (f z) 0) :
    Agree 1 (sel f l j) 0 := by
  induction l using Multiset.induction_on with
  | empty => rw [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one,ite_eq_right hp.ne'];exact Agree.refl _ _
  | cons z l ih =>
    rw [← Nat.sub_add_cancel hp,sel_cons,Nat.sub_add_cancel hp]
    exact (ih fun y hy => hl _ (by simp [hy])).vanish_add ((hl _ (by simp)).vanish_left _)

theorem zero_power {f : Fin m → R} (hp : 0 < j) (hf : ∀ z, Agree 1 (f z) 0) :
    Agree 1 (power f j) 0 := by
  apply agree_sum_zero
  intro i _
  rw [← Nat.sub_add_cancel hp,pow_succ']
  exact (hf i).vanish_left _

theorem compare_product (h : Agree w F G) (h' : Agree w A B)
    (hF : Agree 1 F 0) (hB : Agree 1 B 0) :
    Agree (w+1) (F*A) (G*B) := by
  rw [← agree_sub,show F*A-G*B=(A-B)*F+(F-G)*B by ring]
  exact ((agree_sub.mpr h').vanish_mul hF).vanish_add ((agree_sub.mpr h).vanish_mul hB)

theorem first_newton (t : Matching g x y) (hj : 0 < j) (hm : j ≤ m)
    (hl : ∀ z ∈ l+h, Agree 1 (f z) 0)
    (he : ∀ i ≤ m, Agree w (sel f l i) (sel f h i))
    (hp : ∀ i, Agree w (bracket l h (fun x => f x^i)) 0) :
    Agree (w+1) (bracket l h (fun x => f x^j))
      ((-1:R)^(j+1)*j*(sel f l j - sel f h j)) := by
  let T := (antidiagonal j).filter fun a => a.1 ∈ Set.Ioo 0 j
  let part := fun (z : Fin m → RTree) (a : ℕ × ℕ) =>
    (-1:R)^a.1 * elem (f ∘ z) a.1 * power (f ∘ z) a.2
  have e (i) (hi : i ≤ m) : elem (f ∘ x) i = sel f l i :=
    elem_sel (RingHom.id R) t.left f hi
  have e' (i) (hi : i ≤ m) : elem (f ∘ y) i = sel f h i :=
    elem_sel (RingHom.id R) t.right f hi
  have hv : Agree (w+1) (∑ a ∈ T,part x a) (∑ a ∈ T,part y a) := by
    apply agree_sum
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    have hh := mem_antidiagonal.mp h₁
    obtain ⟨hpos,hlt⟩ := Set.mem_Ioo.mp h₂
    have hp' := hp a.2
    rw [bracket,agree_sub,list_sum t.left,list_sum t.right] at hp'
    unfold part
    rw [e a.1 (by omega),e' a.1 (by omega),mul_assoc,mul_assoc]
    exact (Agree.refl _ _).mul (compare_product (A:=power (f ∘ x) a.2) (B:=power (f ∘ y) a.2) (he a.1 (by omega)) hp'
      (zero_selection hpos fun z hz => hl z (by simp [hz]))
      (zero_power (by omega) (fun i => hl _ (t.inR i))))
  rw [bracket,list_sum t.left,list_sum t.right]
  change Agree _ (power (f ∘ x) j - power (f ∘ y) j) _
  rw [Moments.newton_power _ hj,Moments.newton_power _ hj,e j hm,e' j hm,mul_sub]
  exact (show Agree (w+1) ((_ - ∑ a ∈ T,part x a)-(_ - ∑ a ∈ T,part y a)) (_-_) from
    by simpa only [sub_sub_sub_cancel_right] using
      (((Agree.refl _ ((-1:R)^(j+1)*j*sel f l j)).sub hv).sub
      (Agree.refl _ ((-1:R)^(j+1)*j*sel f h j - ∑ a ∈ T,part y a))))

end StanleyM3.Gamma
