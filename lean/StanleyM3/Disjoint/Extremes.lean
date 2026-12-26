module
public import StanleyM3.Disjoint.Plot

/-! No convex-hull library is needed to rule out a point strictly
between two others on a line. Both extreme slopes in transverse
directions would be missed by that row. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}

def ratio (d u : V) := dot d u / det d u

theorem ratio_eq (hu : u ≠ 0) (hv : v ≠ 0) (he : det u v = 0) (d : V) :
    ratio d u = ratio d v := by
  obtain ⟨c,hc,rfl⟩ := parallel_nonzero hu hv he
  rw [ratio,ratio,det_scale,dot_scale,mul_div_mul_left _ _ hc]

theorem level_ratio (hx : det d x = det d y) (hz : det d x < det d z) :
    ratio d (z-x) ≤ ratio d (z-y) ↔ dot d y ≤ dot d x := by
  rw [ratio,ratio,det_sub,det_sub,dot_sub,dot_sub,← hx,div_le_div_iff_of_pos_right
    (sub_pos.mpr hz),sub_le_sub_iff_left]

theorem upper_ratio (hx : det d x = det d y) (hz : det d z < det d x) :
    ratio d (z-x) ≤ ratio d (z-y) ↔ dot d x ≤ dot d y := by
  rw [ratio,ratio,det_sub,det_sub,dot_sub,dot_sub,← hx,← neg_div_neg_eq,← neg_div_neg_eq (dot d z-dot d y),
    div_le_div_iff_of_pos_right (neg_pos.mpr (sub_neg.mpr hz)),neg_le_neg_iff,sub_le_sub_iff_left]

def incidence (d : V) (D : Fin m → Fin m → V) := ∃ i j, det d (D i j)=0

structure Extreme (d : V) (D : Fin m → Fin m → V) (i j k : Fin m) : Prop where
  bot : det d (D i j) ≠ 0
  top : det d (D i k) ≠ 0
  low : ∀ u v, det d (D u v) ≠ 0 → ratio d (D i j) ≤ ratio d (D u v)
  high : ∀ u v, det d (D u v) ≠ 0 → ratio d (D u v) ≤ ratio d (D i k)

namespace Deck
variable (g : Deck A B D)
include g

theorem transverse (hd : d ≠ 0) (hc : incidence d D) :
    ∃ i j, det d (D i j) ≠ 0 := by
  obtain ⟨i,j,hij⟩ := hc
  by_contra! hh
  exact g.wide_side hd (fun k => g.movement hd (hh k j)) i j hij

theorem extremes (hd : d ≠ 0) (hc : incidence d D) (i : Fin m) :
    ∃ j k, Extreme d D i j k := by
  let t := (univ : Finset (Fin m × Fin m)).filter (fun p => det d (D p.1 p.2) ≠ 0)
  obtain ⟨u,v,huv⟩ := g.transverse hd hc
  have ht : t.Nonempty := ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩⟩
  let f (p : Fin m × Fin m) := ratio d (D p.1 p.2)
  obtain ⟨p,hp,hmin⟩ := exists_min_image t f ht
  obtain ⟨q,hq,hmax⟩ := exists_max_image t f ht
  obtain ⟨j,hj⟩ := g.direction p.1 p.2 i
  obtain ⟨k,hk⟩ := g.direction q.1 q.2 i
  refine ⟨j,k,?_,?_,?_,?_⟩
  · exact fun h => (mem_filter.mp hp).2 (det_flip.mp
      ((det_eq (g.nz _ _) (g.nz _ _) hj d).mpr (det_flip.mp h)))
  · exact fun h => (mem_filter.mp hq).2 (det_flip.mp
      ((det_eq (g.nz _ _) (g.nz _ _) hk d).mpr (det_flip.mp h)))
  · intro x y hxy
    rw [← ratio_eq (g.nz _ _) (g.nz _ _) hj]
    exact hmin (x,y) (mem_filter.mpr ⟨mem_univ _,hxy⟩)
  intro x y hxy
  rw [← ratio_eq (g.nz _ _) (g.nz _ _) hk]
  exact hmax (x,y) (mem_filter.mpr ⟨mem_univ _,hxy⟩)

/-- If the extreme directions are ordinary chords throughout, all
points of a color on the lowest level coincide. -/
theorem lowest (hd : d ≠ 0) (hc : incidence d D)
    (hn : ∀ i j, det d (D i j) ≠ 0 → D i j = B j-A i)
    (hl : ∀ k, det d (A i) ≤ det d (B k)) (he : det d (A i) = det d (A j)) :
    A i=A j := by
  obtain ⟨u,v,hx⟩ := g.extremes hd hc i
  have hu := hn i u hx.bot
  have hv := hn i v hx.top
  have hh (k) (hk : det d (D i k) ≠ 0) :
      det d (A i) < det d (B k) ∧ D j k = B k-A j ∧ det d (D j k) ≠ 0 := by
    have ht := (hl k).lt_of_ne (fun e => hk (by rw [hn i k hk,det_sub,e,sub_self]))
    have hm : A j ≠ B k := fun hh => ht.ne (he.trans (congrArg (det d) hh))
    refine ⟨ht,g.node j k hm,?_⟩
    rw [g.node j k hm,det_sub,← he]
    exact (sub_pos.mpr ht).ne'
  obtain ⟨hu',hu'',hu₀⟩ := hh _ hx.bot
  obtain ⟨hv',hv'',hv₀⟩ := hh _ hx.top
  have hm := hx.low j u hu₀
  have hM := hx.high j v hv₀
  rw [hu,hu'',level_ratio he hu'] at hm
  rw [hv,hv'',level_ratio he.symm (he.symm.trans_lt hv')] at hM
  exact axes hd he (le_antisymm hM hm)

end Deck

theorem in_line (hd : d ≠ 0) (he : det d x = det d y) (hn : x ≠ y) :
    dot d x ≠ dot d y := fun h => hn (axes hd he h)

/-- An interior point misses both directions of extreme slope. -/
theorem interior (g : Deck A A D) (huniq : Function.Injective A) (hd : d ≠ 0)
    (hij : det d (A i) = det d (A j)) (hik : det d (A i) = det d (A k))
    (hl : dot d (A j) < dot d (A i)) (hh : dot d (A i) < dot d (A k)) : False := by
  have he : A i ≠ A j := fun h => hl.ne (congrArg (dot d) h.symm)
  obtain ⟨u,v,h⟩ := g.extremes hd ⟨i,j,by rw [g.node i j he,det_sub,hij,sub_self]⟩ i
  have bound (t) (ht : det d (D i t) ≠ 0) (hne : A i ≠ A t) :
      ∃ r s, det d (D r t) ≠ 0 ∧ det d (D s t) ≠ 0 ∧
        ratio d (D r t) < ratio d (D i t) ∧ ratio d (D i t) < ratio d (D s t) := by
    have hi := g.node i t hne
    have hm : det d (A i) ≠ det d (A t) := fun e => ht (by rw [hi,det_sub,e,sub_self])
    have aux (w) (hw : det d (A i) = det d (A w)) :
        D w t = A t - A w ∧ det d (D w t) ≠ 0 := by
      have hn : A w ≠ A t := fun h => hm (hw.trans (congrArg _ h))
      exact ⟨g.node w t hn,by rw [g.node w t hn,det_sub,← hw]; exact sub_ne_zero.mpr hm.symm⟩
    obtain ⟨hj,hj'⟩ := aux j hij
    obtain ⟨hk,hk'⟩ := aux k hik
    rcases lt_or_gt_of_ne hm with hlt|hlt
    · refine ⟨k,j,hk',hj',?_,?_⟩
      · rw [hi,hk,← not_le,level_ratio hik hlt]; exact hh.not_ge
      rw [hi,hj,← not_le,level_ratio hij.symm (hij.symm.trans_lt hlt)]; exact hl.not_ge
    refine ⟨j,k,hj',hk',?_,?_⟩
    · rw [hi,hj,← not_le,upper_ratio hij hlt]; exact hl.not_ge
    rw [hi,hk,← not_le,upper_ratio hik.symm (hlt.trans_eq hik)]; exact hh.not_ge
  have hu : A i = A u := by
    by_contra hn
    obtain ⟨r,_,hr,_,ht,_⟩ := bound u h.bot hn
    exact ht.not_ge (h.low r u hr)
  have hv : A i = A v := by
    by_contra hn
    obtain ⟨_,s,_,hs,_,ht⟩ := bound v h.top hn
    exact ht.not_ge (h.high s v hs)
  have hx : ∃ t, A i ≠ A t ∧ det d (A i) ≠ det d (A t) := by
    by_contra! hn
    have hx (t) : det d (A t) = det d (A i) := by
      by_cases ht : A i=A t
      · rw [ht]
      exact (hn t ht).symm
    exact g.wide d hd _ hx hx
  obtain ⟨t,hit,ht⟩ := hx
  have hit' : det d (D i t) ≠ 0 := by rw [g.node i t hit,det_sub]; exact sub_ne_zero.mpr ht.symm
  obtain ⟨r,_,hr,_,hlt,_⟩ := bound t hit' hit
  exact hlt.not_ge ((h.high i t hit').trans (by
    have hsame : D i v = D i u := by
      rw [← huniq hv,← huniq hu]
    rw [hsame]; exact h.low r t hr))


def NoThree (A : Fin m → V) := ∀ d : V, d ≠ 0 → ∀ i j k,
  i ≠ j → i ≠ k → det d (A i) = det d (A j) → det d (A i) = det d (A k) → j=k

theorem matched_no_three (g : Deck A A D) (ha : Function.Injective A) : NoThree A := by
  intro d hd i j k hij hik h₁ h₂
  by_contra hjk
  have h₃ := h₁.symm.trans h₂
  have hxy := in_line hd h₁ (ha.ne hij)
  have hxz := in_line hd h₂ (ha.ne hik)
  have hyz := in_line hd h₃ (ha.ne hjk)
  rcases lt_or_gt_of_ne hxy with h|h
  · rcases lt_or_gt_of_ne hyz with h'|h'
    · exact interior g ha hd h₁.symm h₃ h h'
    rcases lt_or_gt_of_ne hxz with hh|hh
    · exact interior g ha hd h₂.symm h₃.symm hh h'
    exact interior g ha hd h₂ h₁ hh h
  rcases lt_or_gt_of_ne hxz with h'|h'
  · exact interior g ha hd h₁ h₂ h h'
  rcases lt_or_gt_of_ne hyz with hh|hh
  · exact interior g ha hd h₃.symm h₂.symm hh h'
  exact interior g ha hd h₃ h₁.symm hh h

theorem matched_clean (g : Deck A A D) (ha : Function.Injective A) : Clean D := by
  intro i j k hjk hh
  let d := D i j
  have hd : d ≠ 0 := g.nz i j
  have hc : incidence d D := ⟨i,j,det_self _⟩
  have ht (u : Fin m) : 1 < count d (D u) := by
    rw [g.rows d hd u i]
    exact count_repeat hjk (det_self _) hh
  have he (u : Fin m) : det d (D u u) = 0 ∧ ∃ v, u ≠ v ∧ det d (A u) = det d (A v) := by
    obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp (ht u)
    have h₁ := g.movement hd (mem_filter.mp hv).2
    have h₂ := g.movement hd (mem_filter.mp hw).2
    by_cases huv : u=v
    · subst v; exact ⟨(mem_filter.mp hv).2,w,hvw,h₂⟩
    have huw : u=w := by_contra fun hn =>
      hvw (matched_no_three g ha d hd u v w huv hn h₁ h₂)
    subst w
    exact ⟨(mem_filter.mp hw).2,v,huv,h₁⟩
  have hn (x y) (hxy : det d (D x y) ≠ 0) : D x y = A y-A x :=
    g.node _ _ (ha.ne (by rintro rfl; exact hxy (he x).1))
  obtain ⟨u,_,hu⟩ := exists_min_image univ (fun i => det d (A i)) ⟨i,mem_univ _⟩
  obtain ⟨v,huv,hv⟩ := (he u).2
  exact ha.ne huv (g.lowest hd hc hn (fun k => hu k (mem_univ _)) hv)

end StanleyM3.Disjoint.Plot
