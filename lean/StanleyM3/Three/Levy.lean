module
public import StanleyM3.Three.Contact

/-! Give the current mark either cost zero or cost one, keeping all
earlier distinguishable marks free. Changing this single cost raises
the cross order by one precisely for unequal current segments. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
open MvPolynomial (pderiv)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


def levy (p : Record q) (e i : ℕ) : ℕ :=
  if i = a-p.b then e else if i ≤ a ∧ Old p (a-i) then 0 else i

theorem levy_current (p : Record q) (e : ℕ) : levy p e (a-p.b) = e := by
  rw [levy,ite_eq_left rfl]

theorem levy_old (p : Record q) (hi : Old p i) (e : ℕ) : levy p e (a-i) = 0 := by
  have hl := hi.1
  have hb := p.half
  rw [levy,ite_eq_right (by omega),ite_eq_left ⟨Nat.sub_le ..,by rwa [Nat.sub_sub_self (by omega)]⟩]

theorem levy_low (p : Record q) (e : ℕ) (hi : i ≤ p.b) : levy p e i = i := by
  have hb := p.half
  have hn : ¬(i ≤ a ∧ Old p (a-i)) := fun h => by have := h.2.1;omega
  rw [levy,ite_eq_right (by omega),ite_eq_right hn]

theorem levy_le (p : Record q) (he : e ≤ 1) (i : ℕ) : levy p e i ≤ i := by
  have hb := p.half
  unfold levy
  split_ifs <;> omega

theorem levy_agree (p : Record q) (he : e ≤ 1) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hc : CostLow (levy p e) n (y.Q-x.Q)) (i : ℕ) :
    Agree (n-levy p e (a-i)) (markRow i x) (markRow i y) := by
  have hh := (hc.pd (a-i)).original (levy_le p he)
  rw [map_sub,agree_sub,← E_eq (q.maximal _ hx),← E_eq (q.maximal _ hy)] at hh
  exact hh.symm

theorem levy_bound (p : Record q) (e : ℕ) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ k) (ho : OldAgree p x y n)
    (hc : Agree (n-e) (markRow p.b x) (markRow p.b y)) :
    CostLow (levy p e) n (y.Q-x.Q) := by
  have ha := p.half
  apply CostLow.of_high (a := a) (L := p.b) _ _ (fun _ hi => levy_low p e hi)
  · intro i hi
    rw [map_sub,agree_sub]
    have he : i = a-p.b ∨ (i ≤ a ∧ Old p (a-i)) := by
      by_contra! h
      exact hi (by rw [levy,ite_eq_right h.1,ite_eq_right (fun b => h.2 b.1 b.2)])
    rcases he with rfl|⟨hu,hv⟩
    · rw [levy_current,Nat.sub_sub_self (by omega),
        ← E_eq (q.maximal _ hx),← E_eq (q.maximal _ hy)]
      exact ⟨le_rfl,hc.symm⟩
    have hm := (ho _ hv).symm.mono (Nat.sub_le n (levy p e i))
    rw [markRow,markRow,E_eq (q.maximal _ hy),E_eq (q.maximal _ hx),Nat.sub_sub_self hu] at hm
    exact ⟨hv.1.le,hm⟩
  · rw [agree_sub]
    exact (Layers.qagree q.toPair (by have := q.half;omega) q.failure.prefix hy hx).mono hn
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le ((bounds y).1.trans_eq (q.maximal y hy))
    ((bounds x).1.trans_eq (q.maximal x hx)))

theorem levy_one (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) (e : ℕ) :
    CostLow (levy p e) 1 (y.Q-x.Q) := by
  exact levy_bound p e hx hy q.positive (fun _ hi => (hi.2 _ hx _ hy).mono
    (p.raw_pos.trans p.raw_lt)) ((mark_agree tr hx hy).mono ((Nat.sub_le ..).trans p.raw_pos))

end StanleyM3.Three

