module
public import StanleyM3.Three.Levy

/-! Proof of the change in cross order. The lower bound uses every
changed partial. A single witnessing partial proves sharpness. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


def charged (p : Record q) (e : ℕ) := HighCol.scaled (cost (levy p e))

def chargeOrder (p : Record q) (e : ℕ) (x y : RTree) :=
  (charged p e y - charged p e x).natTrailingDegree

theorem charge_diff (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h) (e : ℕ) :
    charged p e y - charged p e x = cost (levy p e) (y.Q-x.Q) := by
  rw [charged,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right]

theorem charge_exact (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (h₁ : CostLow (levy p e) n (y.Q-x.Q))
    (h₂ : ¬ CostLow (levy p e) (n+1) (y.Q-x.Q)) :
    chargeOrder p e x y = n := by
  rw [chargeOrder,charge_diff p hx hy]
  have h : HighCol.At (cost (levy p e) (y.Q-x.Q)) n
      ((cost (levy p e) (y.Q-x.Q)).coeff n) := ⟨h₁,rfl⟩
  apply h.order
  intro hz
  apply h₂
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with hh|hh
  · rw [hh,hz]
  exact X_pow_dvd_iff.mp h₁ i hh

theorem charge_same (tr : Trail q true p) (hb : k < p.b)
    (hx : x ∈ l) (hy : y ∈ h) (hs : p.seg x = p.seg y) (he : e ≤ 1) :
    chargeOrder p e x y = contact p x y := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  apply charge_exact p hx' hy'
  · exact levy_bound p e hx' hy' (contact_le p x y) (contact_spec p x y)
      ((contact_same tr hx' hy' hs).mono (Nat.sub_le ..))
  obtain ⟨i,hi,hn⟩ := contact_witness tr hb hx hy
  intro hv
  have hh := levy_agree p he hx' hy' hv i
  rw [levy_old p hi,Nat.sub_zero] at hh
  exact hn hh

theorem charge_different (tr : Trail q true p)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hs : p.seg x ≠ p.seg y) (he : e ≤ 1) :
    chargeOrder p e x y = first (markRow p.b x-markRow p.b y) + e := by
  have hn := distinct_early tr hx hy hs
  have hz : markRow p.b x-markRow p.b y ≠ 0 := by
    intro h
    exact hn (by rw [sub_eq_zero.mp h]; exact Agree.refl _ _)
  let r := first (markRow p.b x-markRow p.b y)
  have hh := starts hz
  have hr : r < p.d := lt_of_not_ge (fun h => hn (agree_sub.mp (hh.1.mono h)))
  apply charge_exact p hx hy
  · apply levy_bound p e hx hy (le_trans (show r+e ≤ p.d by omega) tr.small)
    · exact fun _ hi => (hi.2 x hx y hy).mono (by omega)
    rw [Nat.add_sub_cancel]
    exact agree_sub.mp hh.1
  intro hv
  have hh' := levy_agree p he hx hy hv p.b
  rw [levy_current] at hh'
  exact hh.2 (layers_agree (agree_sub.mpr hh') (by omega))

theorem charge_shift (tr : Trail q true p) (hb : k < p.b)
    (hx : x ∈ l) (hy : y ∈ h) :
    chargeOrder p 1 x y = chargeOrder p 0 x y + if p.seg x = p.seg y then 0 else 1 := by
  by_cases he : p.seg x = p.seg y
  · rw [ite_eq_left he,charge_same tr hb hx hy he (by decide),
      charge_same tr hb hx hy he (by decide),add_zero]
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  rw [ite_eq_right he,charge_different tr hx' hy' he (by decide),
    charge_different tr hx' hy' he (by decide),add_zero]

end StanleyM3.Three

