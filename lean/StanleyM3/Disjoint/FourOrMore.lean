module
public import StanleyM3.Disjoint.Clash

/-! ## Section 7, four or more branches

After each disjoint record the next variation is within the linear
range by the full completion interval. Its new segment is again
disjoint, but its order is strictly smaller. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

/-- Only disjointness at the immediately preceding record is needed. -/
def Preceded (r : Record q) :=
  r.b=k ∨ ∃ t : Record q, Trail q false t ∧ t.disjoint ∧ t.Next (r.b-t.b)

/-- Proposition alphalinear. -/
theorem alphalinear (hm : 4 ≤ m) (n : r.Next e) (tr : Trail q false r)
    (hd : r.disjoint) (hp : Preceded r) :
    ∀ x ∈ l, ∀ y ∈ h, r.new e x ≠ r.new e y := by
  have hh : 2*(r.b+e)<a := by have := room_four tr hd hm;have := n.bounded;omega
  rcases n.alphamatch tr hd (by omega) with he|⟨he,hn⟩
  · exact he
  obtain ⟨x,y,p,w,g⟩ := paired n tr hd hh he hn
  rcases hp with hb|⟨t,ht,h₁,h₂⟩
  · exact (g.no_initial hm hb).elim
  exact (g.no_later hm ht h₁ h₂).elim

theorem smaller (hm : 4 ≤ m) (tr : Trail q false r) (hd : r.disjoint) (hp : Preceded r) :
    ∃ t : Record q, t.d < r.d ∧ Trail q false t ∧ t.disjoint ∧ Preceded t := by
  obtain ⟨e,n⟩ := geomnext tr hd
  have hh : 2*(r.b+e)<a := by have := room_four tr hd hm;have := n.bounded;omega
  obtain ⟨t,hb,hs,hc⟩ := n.extend hh
  refine ⟨t,hs.trans_lt (n.bounded.trans_lt r.geo_lt),n.trail tr hb (by simp),?_,
    .inr ⟨r,tr,hd,by rw [hb,Nat.add_sub_cancel_left]; exact n⟩⟩
  intro x hx y hy he
  exact alphalinear hm n tr hd hp _ hx _ hy
    ((hc _ (by simp [hx]) _ (by simp [hy])).mp he)

/-- Disjointness at the first failure is impossible for m ≥ 4. -/
theorem four_or_more (q : Alpha a m s c k l h u v) (hm : 4 ≤ m) : False := by
  have he : ∃ d, ∃ r : Record q, r.d=d ∧ Trail q false r ∧ r.disjoint ∧ Preceded r := by
    obtain ⟨r,hb,hd⟩ := q.initial
    exact ⟨r.d,r,rfl,.initial _ hb,hd,.inl hb⟩
  obtain ⟨r,hr,tr,hd,hp⟩ := Nat.find_spec he
  obtain ⟨t,ht,tt,h₁,h₂⟩ := smaller hm tr hd hp
  exact Nat.find_min he (ht.trans_eq hr) ⟨t,rfl,tt,h₁,h₂⟩

end StanleyM3.Disjoint
