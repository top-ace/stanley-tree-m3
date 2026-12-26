module
public import StanleyM3.Three.MatchedWeights

/-! If the current types match, an old mark detecting the closest
paired difference provides a nonzero annihilating row. The inverse
minor excludes a further quiet step. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open Obstruction (skipCost_coeff)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h}

theorem aligned_weight (p : Record q) (f : RTree → R) (D : Deck 3 l h) {j : Fin 3}
    (h₀ : p.d ≤ n)
    (hl : ∀ i, Agree n (f (D.left i)) (f (D.right i)))
    (hs : ¬Agree (n+1) (f (D.left j)) (f (D.right j))) :
    (∀ i, X^(n-p.d) ∣ jump D (columnAt p.d f) i) ∧
      (weights D (columnAt p.d f) (n-p.d) j).coeff 0 ≠ 0 := by
  constructor
  · intro i
    exact tail_precision ((hl i).mono (by omega))
  intro he
  rw [weights,skipCost_coeff,Nat.add_zero,jump,coeff_sub,columnAt,columnAt,tail_coeff,
    tail_coeff,Nat.add_sub_of_le h₀,sub_eq_zero] at he
  apply hs
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
  · rw [e];exact he
  exact hl j i e

theorem weight_row (tr : Trail q true p) (hb : k < p.b) (D : Deck 3 l h) :
    ∃ w : Trio R[X], (∃ i, (w i).coeff 0 ≠ 0) ∧ Against p.d w (fun _ => 1) ∧
      ∀ F : RTree → R, Observable a k l h (columnAt 0 F) →
      (∀ i, Agree (contact p (D.left i) (D.right i)) (F (D.left i)) (F (D.right i))) →
      Against p.d w (plusSide D F) := by
  let μ := fun i => contact p (D.left i) (D.right i)
  obtain ⟨j,_,hj⟩ := univ.exists_min_image μ univ_nonempty
  have hl (i) : D.left i ∈ l+h := by simp [D.left_mem]
  have hr (i) : D.right i ∈ l+h := by simp [D.right_mem]
  obtain ⟨r,hOld,hne⟩ := contact_witness tr hb (D.left_mem j) (D.right_mem j)
  have h₀ : p.d ≤ μ j := contact_ge tr (hl j) (hr j)
  have hk : μ j ≤ k := contact_le ..
  have hs (i) : Agree (μ j) (markRow r (D.left i)) (markRow r (D.right i)) :=
    (contact_spec p _ _ r hOld).mono (hj i (mem_univ i))
  have hn : μ j - p.d + p.d ≤ k := by omega
  obtain ⟨hd,hu⟩ := aligned_weight p (markRow r) D h₀ hs hne
  have ho := Observable.mark q (i := r) (by have := hOld.1;have := p.half;omega) tr.small hOld.2
  refine ⟨_,⟨j,hu⟩,against_unit hd (mono_dvd (ho.first q) hn),?_⟩
  intro F hF he
  have ha : (fun z => wt (F z)) = columnAt 0 F := by
    funext z
    ext i : 2
    rw [columnAt,tail_coeff,zero_add]
    rfl
  apply weighted_transfer (g := fun z => wt (F z)) hd
  · intro i
    exact close_wt ((he i).mono ((show μ j - p.d+p.d ≤ μ j by omega).trans
      (hj i (mem_univ i))))
  rw [show (fun z => columnAt p.d (markRow r) z * wt (F z)) =
    (fun z => columnAt p.d (markRow r) z * columnAt 0 F z) from
      funext fun z => congrArg (columnAt p.d (markRow r) z * ·) (congrFun ha z)]
  exact mono_dvd (ho.joint q hF) hn

theorem advance_matched (tr : Trail q true p) (hb : k < p.b)
    (hp : p.matched) (ha : 2*(p.b+p.raw) < a) : Proceed p := by
  by_contra hn
  obtain ⟨G,hq⟩ := quiet tr ha hn
  obtain ⟨D,hD⟩ := matched_trio hp
  obtain ⟨w,hu,h₀,hw⟩ := weight_row tr hb D
  have hl (i) : D.left i ∈ l+h := by simp [D.left_mem]
  have hr (i) : D.right i ∈ l+h := by simp [D.right_mem]
  exact hD.contra hq hu h₀
    (hw _ (Observable.mark q p.half (Nat.zero_le _) (fun _ _ _ _ _ hi => by omega))
      (fun i => contact_same tr (hl i) (hr i) (hD.paired i)))
    (hw _ (Observable.mark q ha (Nat.zero_le _) (fun _ _ _ _ _ hi => by omega))
      (fun i => hq.contact_follow (hl i) (hr i) (hD.paired i)))

theorem rawmatched (tr : Trail q true p) (hb : k < p.b) :
    (p.disjoint ∨ p.matched) ∧ (p.matched → 2*(p.b+p.raw) < a → Proceed p) :=
  ⟨classify tr hb,advance_matched tr hb⟩

end StanleyM3.Three

