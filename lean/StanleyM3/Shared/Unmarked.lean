module
public import StanleyM3.Shared.Panel

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma)
variable {S : Type} [CommRing S] (φ : Z →+* S)
def unmarked (l h : Multiset RTree) := pencil φ (fun _ => 1) l-pencil φ (fun _ => 1) h

theorem unmarked_map (l : Multiset RTree) :
    unmarked φ l h = lin (atom φ) (fun _ => 1) l - lin (atom φ) (fun _ => 1) h := by
  simp only [unmarked,pencil,map_one]

theorem unmarked_embed (l h : Multiset RTree) (i j : ℕ) :
    (residual embed (fun _ => 1) l h j).coeff i =
      layer (Pairing.panel l h (fun _ => 1) j) i := by
  have he : (wt.toRingHom ∘ Q) = atom embed := (funext atom_embed).symm
  have e (l : Multiset RTree) :
      (Pairing.pencil (fun _ => 1) l).map wt.toRingHom = pencil embed (fun _ => 1) l := by
    change (lin Q (fun _ => 1) l).map wt.toRingHom = _
    rw [lin_map,he]
    simp only [Function.comp_def,pencil,map_one]
  rw [Pairing.panel,layer]
  change _ = (wt.toRingHom _).coeff i
  rw [← coeff_map,Polynomial.map_sub,e,e];rfl

theorem unmarked_low (g : Gamma a m s k l h u) (hj : j < m-1) :
    X^a ∣ (unmarked φ l h).coeff j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hv := Nat.mul_le_mul_right a hj
  rw [Nat.succ_mul] at hv
  let w := g.stage le_rfl g.short g.upper
  have hs := w.constant (Pairing.low_degree (F:=1) (by simp))
  apply residual_zero φ
  rw [unmarked_embed]
  exact w.weight_low hs (by omega)

theorem lin_one (f : RTree → S) (l : Multiset RTree) :
    (lin f (fun _ => 1) l).coeff l.card = 1 := by rw [lin_top];simp

theorem lin_second (f : RTree → S) (hl : 0 < l.card) :
    (lin f (fun _ => 1) l).coeff (l.card-1) = (l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp at hl
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.add_sub_cancel,Multiset.map_cons,Multiset.sum_cons]
    by_cases hn : l = 0
    · subst l
      simp only [Multiset.card_zero,lin_zero,Multiset.map_cons,Multiset.map_zero,
        Multiset.prod_cons,Multiset.prod_zero,mul_one,Multiset.sum_zero,add_zero]
    have hh := Multiset.card_pos.mpr hn
    have e := lin_step f (fun _ => 1) x l (l.card-1)
    rwa [Nat.sub_add_cancel hh,lin_one,ih hh,mul_one,one_mul] at e

theorem lin_card (g f : RTree → S) (l : Multiset RTree) : (lin g f l).natDegree ≤ l.card := by
  classical
  exact (lin_bound ..).trans (Multiset.card_le_card (Multiset.filter_le _ _))

theorem unmarked_degree (q : Pair a m s l h u u) :
    (unmarked φ l h).natDegree ≤ m-1 := by
  classical
  rw [unmarked_map]
  have hd (t : Multiset RTree) : (lin (atom φ) (fun _ => 1) t).natDegree ≤ t.card :=
    lin_card ..
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e : j=m
  · rw [e,coeff_sub,← q.lenL,lin_one,q.lenL,← q.lenR,lin_one,sub_self]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le ..).trans_lt
    (max_lt ((hd l).trans_lt (by rw [q.lenL];omega)) ((hd h).trans_lt (by rw [q.lenR];omega))))

theorem unmarked_next (q : Pair a m s l h u u) :
    (unmarked φ l h).coeff (m-1) = (l.map (atom φ)).sum - (h.map (atom φ)).sum := by
  have ht := q.three
  rw [unmarked_map,coeff_sub,← q.lenL,lin_second _ (by rw [q.lenL];omega),q.lenL,
    ← q.lenR,lin_second _ (by rw [q.lenR];omega)]


theorem lower_coeff (ha : ∀ x ∈ l, x.order = a) (hi : i < a) :
    (l.map (atom φ)).sum.coeff i = φ ((weight (l.map Pz).sum).coeff i) := by
  rw [weight_sum]
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,coeff_add,map_add,
      atom_coeff φ (ha x (by simp)) hi,ih (fun y hy => ha y (by simp [hy]))]

theorem unmarked_top_ne (q : Pair a m s l h u u) (hn : φ (differenceZ l h) ≠ 0) :
    ¬ X^a ∣ (unmarked φ l h).coeff (m-1) := by
  rw [unmarked_next φ q]
  intro hh
  let D := weight (differenceZ l h)
  have he : D.natDegree < a := by
    unfold D differenceZ
    rw [map_sub]
    exact (natDegree_sub_le ..).trans_lt (max_lt (sum_degree q.left q.pos)
      (sum_degree q.right q.pos))
  have hz : D.map φ = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    rw [coeff_zero,coeff_map]
    by_cases hi : i < a
    · have e := X_pow_dvd_iff.mp hh i hi
      rw [coeff_sub,lower_coeff φ q.left hi,lower_coeff φ q.right hi,← map_sub,
        ← coeff_sub,← map_sub] at e
      exact e
    rw [coeff_eq_zero_of_natDegree_lt (he.trans_le (not_lt.mp hi)),map_zero]
  apply hn
  have e := congrArg (eval (φ 1)) hz
  rw [eval_map_apply,eval_zero] at e
  rwa [← weight_one (differenceZ l h)]


theorem coeff_edge {F G : S[X]} (hh : ∀ i < j, F.coeff i = 0) :
    (F*G).coeff j = F.coeff j * G.coeff 0 := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (j,0) (by simp)]
  rintro ⟨u,v⟩ huv hn
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hn
  rw [hh u (by omega),zero_mul]

variable [IsDomain S]
theorem cancel_mod {F G : S[X]} (hg : G.coeff 0 ≠ 0) (he : X^n ∣ F*G) : X^n ∣ F := by
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have h := X_pow_dvd_iff.mp he _ hj
    rw [coeff_edge (fun u hu => ih u hu (by omega))] at h
    exact (mul_eq_zero.mp h).resolve_right hg

theorem unmarked_nonzero (g : Gamma a m s k l h u) (hx : x ∈ l)
    (hn : φ (differenceZ l h) ≠ 0) :
    ¬ X^a ∣ (h.map fun y => atom φ y - atom φ x).prod := by
  let B := -atom φ x
  let D := unmarked φ l h
  have he : D.eval B = - (h.map fun y => atom φ y-atom φ x).prod := by
    rw [show D = _ from unmarked_map φ (h:=h) l,eval_sub,lin_eval,lin_eval]
    simp only [B,mul_one,← sub_eq_add_neg]
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,sub_self _⟩),zero_sub]
  intro hdiv
  apply unmarked_top_ne φ g.toPair hn
  have hz : X^a ∣ D.eval B := by rw [he]; exact dvd_neg.mpr hdiv
  have h₀ : (B^(m-1)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_pow]
    apply pow_ne_zero
    rw [← coeff_zero_eq_eval_zero,show B = -_ from rfl,coeff_neg,atom_unit]
    exact neg_ne_zero.mpr one_ne_zero
  refine cancel_mod h₀ ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (unmarked_degree φ g.toPair)),
    Finset.sum_range_succ] at hz
  exact (dvd_add_right (Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (unmarked_low φ g (Finset.mem_range.mp hj)) _)).mp hz

end StanleyM3.Shared
