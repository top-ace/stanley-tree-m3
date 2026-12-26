module
public import StanleyM3.Three.Complement

/-! The strengthened spacing bound after a genuine matching. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]} {w : ℕ} {H : R}

theorem Source.first_change (s₀ : Source p x y j d n f) : swing x j n f j ≠ 0 := by
  have hj := s₀.j_pos
  have hn := s₀.positive
  rw [swing,event_below (show j-n<j by omega),sub_zero,event_same s₀.actual,ite_eq_left le_rfl]
  exact s₀.ne

theorem Source.budget (s₀ : Source p x y j d n f) (hx : x ∈ l+h)
    (hr : CubicRow a p.b n w l h u v (swing x j n f) H) :
    3*p.b+j+s+2 ≤ a+w := by
  let M := a+w-(2*p.b+s+1)
  have ha := p.half
  have hj := s₀.upto
  have hl := hr.raw_limit q hj s₀.first_change
  by_contra! h
  apply s₀.telescope hx
  apply reflected_sum M
  · intro i hi hv
    have he := hr.raw_limit q hi hv
    have hb : j ≤ i := by
      by_contra! ht
      rw [swing,event_below ht,event_below (show i-n<j by omega),sub_self] at hv
      exact hv rfl
    unfold M
    omega
  intro i hi r hr' he
  apply hr.complement q hi hr'
  unfold M at he
  omega

/-- At least one record strictly after k was disjoint, and spacing by
the original first weights was maintained. A current matching then
leaves room for all marks through b+k. -/
theorem allcomplete (tr : Journey q p) (hp : p.matched) : 2*p.b+2*k < a := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨y,j,d,n,f,w,H,hs,_,he,hw,hr⟩ := matched_row tr hp hx
  have hb := hs.budget (by simp [hx]) hr
  have hl := hs.late
  have hd := hs.degree
  have hp' := p.geo_le
  rcases hs.step with h|h
  · exfalso
    apply hs.changed
    rw [h.1];exact he
  omega

theorem matched_step (tr : Journey q p) (hp : p.matched) :
    ∃ z, Step p z ∧ z.raw < p.raw := by
  have ha := allcomplete tr hp
  have ht := below_k tr.trail
  obtain ⟨e,he,hv⟩ := advance_matched tr.trail tr.later hp (by omega)
  obtain ⟨z,hz,hd,_⟩ := hv.extend (by omega)
  have hs : Step p z := ⟨tr.trail,by rwa [hz,Nat.add_sub_cancel_left],by omega⟩
  exact ⟨z,hs,z.raw_lt.trans_le hs.descending⟩

end StanleyM3.Three

