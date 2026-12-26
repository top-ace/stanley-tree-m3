module
public import StanleyM3.M3.Cluster

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → R}

theorem Precision.long_inverse (J : Precision n π) (hn : n ≤ a) (x : RTree) :
    π (invPoly a x) = revQ π x := by
  have e := (precision a).inverse x
  have he : Agree a (invPoly a x * x.Q) 1 := by
    apply (precision a).eq.mp
    rw [map_mul,map_one,e,revQ,Ring.inverse_mul_cancel _ ((precision a).attach x)]
  have hv := J.eq.mpr (he.mono hn)
  rw [map_mul,map_one] at hv
  apply (J.attach x).mul_right_cancel
  rw [revQ,Ring.inverse_mul_cancel _ (J.attach x),hv]

theorem Precision.group_match (J : Precision (a-d*k) π)
    (q : Pair a m s l h u u) (z : ClassSplit f l h)
    (hd : d = z.mask.card) (hh : 2*k < a)
    (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B+f x)
    (hf : ∀ x ∈ l+h, Pure k (f x)) (h₁ : d ≤ j) (h₂ : j < d+z.ls.card) :
    Match z.ls z.hs (fun x => revQ π x^j) := by
  subst d
  have hm := q.lenR
  rw [z.right,Multiset.card_add,← z.sizes,← z.degree] at hm
  have he := J.eq.mpr ((precision a).chosen q z hh hs hf h₁ (by omega))
  rw [map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map] at he
  simp only [Function.comp_def,map_pow,J.long_inverse (Nat.sub_le a _)] at he
  exact he

theorem group_high (q : Pair a m s l h u u) (z : ClassSplit f l h)
    (hh : 2*k < a) (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B+f x)
    (hf : ∀ x ∈ l+h, Pure k (f x)) :
    Agree (a-z.mask.card*k) (z.hs.map fun y => y.Q-z.base.Q).prod 0 := by
  let n := a-z.mask.card*k
  have hd := z.degree
  have he := z.extra
  obtain ⟨I,hI,hq⟩ := jet_ideal n
  apply jet_zero.mp
  exact cluster_vanish (precision n) hI hq z.sizes z.onL
    (show 0 < z.mask.card by omega) (fun j hj hl =>
      (precision n).group_match q z rfl hh hs hf hj hl)

theorem prod_agree {f : RTree → R} (h : ∀ y ∈ l, Agree k (f y) 0) :
    Agree (l.card*k) (l.map f).prod 0 := by
  induction l using Multiset.induction_on with
  | empty => intro i hi;simp at hi
  | cons y l ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm,Multiset.map_cons,Multiset.prod_cons]
    exact (h y (by simp)).vanish_mul (ih fun z hz => h z (by simp [hz]))

theorem Pair.genuineQ (q : Pair a m s l h u v) (hx : x ∈ l) :
    Starts (gap l h u v) (h.map fun y => y.Q-x.Q).prod := by
  have hh : h.map (fun y => y.Q-x.Q) = h.map (fun y => tailQ y-tailQ x) := by
    refine Multiset.map_congr rfl (fun y hy => ?_)
    rw [tailQ,tailQ,q.left _ hx,q.right _ hy,sub_sub_sub_cancel_right]
  rw [hh]; exact q.genuine hx

/-- Only one nonempty label class must be isolated. Drop one copy of a
duplicated label outside it. The resulting polynomial costs sufficiently
little precision to force a contradiction at any genuine root in the class. -/
theorem Pair.repeated (q : Pair a m s l h u u) (_hk : 0 < k)
    (hh : 2*k < a) (hl : Layers (l+h) k)
    (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B + layer x.P k)
    (hn : ¬ Common (l+h) (fun x => layer x.P k))
    (he : l.map (fun x => layer x.P k) = h.map (fun x => layer x.P k)) :
    (l.map (fun x => layer x.P k)).Nodup := by
  by_contra hd
  obtain ⟨z⟩ := class_split he hn hd
  have hv := group_high q z hh hs (fun x _ => layer_pure _ _)
  have hw : Agree (z.ht.card*k) (z.ht.map (fun y => y.Q-z.base.Q)).prod 0 := by
    refine prod_agree (fun y hy => agree_sub.mpr ?_)
    have hy' : y ∈ h := by rw [z.right];exact Multiset.mem_add.mpr (.inr hy)
    exact hl.qagree q (by omega) (Multiset.mem_add.mpr (.inr hy'))
      (Multiset.mem_add.mpr (.inl z.actual_base))
  have hm := hv.vanish_mul hw
  rw [← Multiset.prod_add,← Multiset.map_add] at hm
  have hfull := q.genuineQ z.actual_base
  have hq : (z.hs+z.ht).map (fun y => y.Q-z.base.Q) = h.map (fun y => y.Q-z.base.Q) :=
    congrArg (Multiset.map _) z.right.symm
  rw [hq] at hm
  have hh' := hm.le_first hfull.ne
  rw [hfull.first_eq,← z.degree,Nat.succ_mul] at hh'
  have ht := q.gap_lt
  omega

end StanleyM3.M3
