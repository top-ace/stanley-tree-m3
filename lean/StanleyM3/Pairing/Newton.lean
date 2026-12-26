module
public import StanleyM3.Pairing.Projection
public import StanleyM3.M3.Repeated
public import StanleyM3.Moments.Nodal

/-! Newton identities in the truncated weight ring. We use one arbitrary
direction at a time, and then polarize the resulting power identities. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e : ℕ} {f g : RTree → R} {S : Type} [CommRing S]

theorem lin_reverse (g f : RTree → R) (l : Multiset RTree) :
    reflect l.card (linProd g f l) = linProd f g l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,reflect_one]
  | cons x l ih =>
    have hd : (C (g x)+X*C (f x)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
    rw [Multiset.card_cons,Nat.add_comm,lin_cons,lin_cons,
      reflect_mul _ _ hd (lin_degree g f l),ih,reflect_add]
    have he (A : R) : reflect 1 (C A) = X * C A := by
      rw [reflect_C,pow_one,mul_comm]
    have hf : reflect 1 (X*C (f x)) = C (f x) := by
      rw [mul_comm,← pow_one (X:R[X]),reflect_C_mul_X_pow,revAt_le le_rfl]
      simp
    rw [he,hf,add_comm]

theorem lin_sel (f : RTree → R) (l : Multiset RTree) (hj : j ≤ l.card) :
    (linProd f (fun _ => 1) l).coeff j = sel f l (l.card-j) := by
  rw [← lin_reverse,coeff_reflect,revAt_le hj]
  simp only [sel,linProd,map_one]

theorem elem_sel (π : R →+* S) {xs : Fin m → RTree} (hx : univ.val.map xs = l)
    (f : RTree → R) (hj : j ≤ m) :
    Moments.elem (fun i => π (f (xs i))) j = π (sel f l j) := by
  have hc : l.card = m := by rw [← hx,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  have ht : m-j ≤ l.card := by omega
  have he := Multiset.prod_X_add_C_coeff' l (fun z => π (f z)) ht
  rw [hc,Nat.sub_sub_self hj] at he
  have hmap : (linProd f (fun _ => 1) l).map π =
      (l.map fun z => X + C (π (f z))).prod := by
    simp only [linProd,Polynomial.map_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,map_one,mul_one,
      add_comm]
  rw [← hmap,coeff_map,lin_sel f _ ht,hc,Nat.sub_sub_self hj] at he
  rw [he,← hx,Multiset.map_map]
  rfl

theorem newton_match (π : R →+* S) (p : Pair a m s l h u u)
    (he : ∀ j ≤ n, j ≤ m → π (sel f l j) = π (sel f h j)) :
    Match l h (fun x => π (f x)^n) := by
  obtain ⟨xs,hx⟩ := listing l p.lenL
  obtain ⟨ys,hy⟩ := listing h p.lenR
  rw [Match,list_sum hx,list_sum hy]
  apply Moments.power_of_elem (x := fun i => π (f (xs i))) (y := fun i => π (f (ys i)))
  intro j hj
  by_cases hm : j ≤ m
  · rw [elem_sel π hx f hm,elem_sel π hy f hm,he j hj hm]
  rw [Moments.elem_vanish _ (by simp; omega),Moments.elem_vanish _ (by simp; omega)]

theorem Stage.powers (w : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f) (n : ℕ) :
    Agree (m*k) (l.map fun x => f x^n).sum (h.map fun x => f x^n).sum := by
  have he := newton_match (S := Jet (m*k)) (jet (m*k)).toRingHom w.toPair (f := f) (n := n)
    (fun j _ _ => jet_eq.mpr (w.sel_agree hf j))
  rw [← jet_eq,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_pow]
  exact he

theorem Gamma.theta (g : Gamma a m s k l h u) : Supports a k 0 (l+h) (label k) :=
  (g.stage le_rfl g.short g.upper).theta (.inr rfl)

theorem Gamma.sel (g : Gamma a m s k l h u) (hj : j < m) :
    M3.sel (label k) l j = M3.sel (label k) h j := by
  have ht (z : RTree) : (wt (label k z)).natDegree ≤ k := by
    rw [label,layer_pure]; exact natDegree_C_mul_X_pow_le ..
  have hh := Nat.mul_lt_mul_of_pos_right hj g.positive
  exact ((g.stage le_rfl g.short g.upper).sel_agree g.theta j).eq_of_bound
    ((sel_bound (f := label k) (fun z _ => ht z) j).trans_lt hh)
    ((sel_bound (f := label k) (fun z _ => ht z) j).trans_lt hh)

theorem Gamma.powers (g : Gamma a m s k l h u) (hj : j < m) :
    Match l h (fun x => label k x^j) := by
  exact newton_match (RingHom.id R) g.toPair (f := label k) (n := j)
    (fun _ hi _ => g.sel (hi.trans_lt hj))

end StanleyM3.Pairing

