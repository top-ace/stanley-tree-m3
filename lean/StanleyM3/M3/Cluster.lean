module
public import StanleyM3.M3.SelectClass
public import StanleyM3.Moments.Rows
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Finset
variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → S}

theorem listing (l : Multiset RTree) (he : l.card = n) :
    ∃ x : Fin n → RTree, univ.val.map x = l := by
  have h : l.toList.length = n := (Multiset.length_toList l).trans he
  subst n
  rw [← Multiset.length_toList l]
  exact ⟨l.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

theorem list_sum {x : Fin n → RTree} (he : univ.val.map x = l) (f : RTree → S) :
    (l.map f).sum = ∑ i, f (x i) := by
  rw [← he,Multiset.map_map]; rfl

theorem list_prod {x : Fin n → RTree} (he : univ.val.map x = l) (f : RTree → S) :
    (l.map f).prod = ∏ i, f (x i) := by
  rw [← he,Multiset.map_map]; rfl

theorem elem_prod (f : Fin n → S) : Moments.elem f n = ∏ i, f i := by
  have e : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using Finset.powersetCard_self (univ : Finset (Fin n))
  rw [Moments.elem,Finset.esymm_map_val,e,sum_singleton]

variable [Algebra ℚ S]
theorem cluster {I : Ideal S} (hI : I^m = ⊥) (he : l.card = h.card)
    (hf : ∀ x, f x - 1 ∈ I) (hd : 0 < d)
    (hp : ∀ j, d ≤ j → j < d+l.card → Match l h (fun x => f x ^ j)) :
    (l.map (fun x => f x-1)).prod = (h.map (fun x => f x-1)).prod := by
  obtain ⟨x,hx⟩ := listing l rfl
  obtain ⟨y,hy⟩ := listing h he.symm
  let b := fun i : Fin l.card => d+i.val
  have hb : Function.Injective b := fun i j e => Fin.ext (Nat.add_left_cancel e)
  let u := fun i => f (x i) - 1
  let v := fun i => f (y i) - 1
  have h (i : Fin l.card) : Moments.row m (b i) u = Moments.row m (b i) v := by
    have hi := i.isLt
    have ht : b i ≠ 0 := by unfold b;omega
    have e := hp (b i) (by unfold b;omega) (by unfold b;omega)
    unfold Match at e
    rw [list_sum hx,list_sum hy] at e
    simpa only [Moments.row,ite_eq_right ht,Moments.power,u,v,add_sub_cancel] using e
  have hall := Moments.power_eq_of_rows (x:=u) (y:=v) hb (fun i => hf _) (fun i => hf _)
    hI (.inl (Fintype.card_fin _).le) h
  rw [list_prod hx,list_prod hy]
  exact (elem_prod u).symm.trans ((Moments.elem_of_power (fun j _ => hall j)).trans (elem_prod v))


omit [Algebra ℚ S] in
theorem cluster_mem {I : Ideal S} (J : Precision n π)
    (hI : ∀ y : RTree, π y.Q - 1 ∈ I) (x y : RTree) :
    π x.Q * revQ π y - 1 ∈ I := by
  have e : π x.Q * revQ π y - 1 = (π x.Q-1-(π y.Q-1))*revQ π y := by
    rw [sub_sub_sub_cancel_right,sub_mul,revQ,Ring.mul_inverse_cancel _ (J.attach _)]
  rw [e]
  exact I.mul_mem_right _ (I.sub_mem (hI x) (hI y))

theorem cluster_vanish {I : Ideal S} (J : Precision n π) (hI : I^m = ⊥)
    (hu : ∀ y : RTree, π y.Q-1 ∈ I) (he : l.card = h.card) (hx : x ∈ l)
    (hd : 0 < d) (hp : ∀ j, d ≤ j → j < d+l.card → Match l h (fun y => revQ π y ^ j)) :
    π (h.map (fun y => y.Q-x.Q)).prod = 0 := by
  let f := fun y : RTree => π x.Q * revQ π y
  have hm (j) (hj : d ≤ j) (hl : j < d+l.card) : Match l h (fun y => f y ^ j) := by
    exact ((hp j hj hl).scale (π x.Q^j)).congr (fun y _ => (mul_pow _ _ _).symm)
  have h₀ := cluster (f:=f) hI he (cluster_mem J hu x) hd hm
  have ze : (l.map fun y => f y-1).prod = 0 := by
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨x,hx,by rw [show f x = 1 from Ring.mul_inverse_cancel _ (J.attach _),sub_self]⟩
  rw [ze] at h₀
  have hg (y : RTree) : π (x.Q-y.Q) = (f y-1)*π y.Q := by
    rw [map_sub,sub_mul,one_mul]
    unfold f revQ
    rw [mul_assoc,Ring.inverse_mul_cancel _ (J.attach _),mul_one]
  have hg' (y : RTree) : π (y.Q-x.Q) = (f y-1)*(-π y.Q) := by
    rw [mul_neg,← hg,← map_neg,neg_sub]
  rw [map_multiset_prod,Multiset.map_map,show (π ∘ fun y => y.Q-x.Q) =
    (fun y => (f y-1)*(-π y.Q)) from funext hg',Multiset.prod_map_mul,← h₀,zero_mul]

omit [Algebra ℚ S] in
theorem quotient_ideal (χ : R[X] →+* S) (hz : χ (X^n) = 0) :
    ∃ I : Ideal S, I^n = ⊥ ∧ ∀ y : RTree, χ (wt y.Q) - 1 ∈ I := by
  refine ⟨Ideal.span {χ X},?_,?_⟩
  · rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_bot,← map_pow,hz]
  intro y
  rw [Ideal.mem_span_singleton]
  have h : X ∣ wt y.Q-1 := X_dvd_iff.mpr (by rw [coeff_sub,
    show (wt y.Q).coeff 0 = 1 from (bounds y).2]; simp)
  have e := map_dvd χ h
  rw [map_sub,map_one] at e
  exact e

theorem jet_ideal (n : ℕ) : ∃ I : Ideal (Jet n), I^n = ⊥ ∧
    ∀ y : RTree, jet n y.Q - 1 ∈ I :=
  quotient_ideal (S:=Jet n) (Ideal.Quotient.mk (truncation n))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

end StanleyM3.M3
