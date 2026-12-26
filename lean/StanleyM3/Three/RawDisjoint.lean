module
public import StanleyM3.Three.Correction

/-! Original-weight descent at a disjoint record. The argument treats
the initial and later cases with one normalized square calculation. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {T : RTree → R[X]}

namespace Quiet
variable (w : Quiet p G)
include w

theorem short_tests (D : Deck 3 l h) : Absorbs a k (reach p) D (perpendicular (residue p D)) := by
  intro f hf i hi
  have hZ (r) (hr : r < reach p) :
      track D (probe p G) r ∈ affineLine (track D (probe p G) 0) := by
    rw [w.probe_zero D]
    exact w.probe_early D hr
  rw [← w.probe_zero D]
  exact first_perp (balance D (hf.first q)) (pairing D (w.observable.joint q hf))
    hZ ((reach_le p).trans (below_k w.trail).le) hi

theorem long_tests (ht : Supplies p D T) (hn : 2*reach p ≤ p.raw) (hi : i < 2*reach p) :
    track D (signal p) i ∈ perpendicular (residue p D) := by
  let W := perpendicular (residue p D)
  have hw := w.short_tests D
  have hn' := reach_le p
  have hd := p.raw_lt
  have h₁ : (1:V) ∈ W := by
    apply perp_base
    rw [← w.probe_zero D]
    exact balance D (w.observable.first q) _ q.positive
  have hs : D.InSpace W (segmentP p) := by
    apply segment_space w.trail h₁ (hw _ (observe w.trail))
    unfold reach at hn ⊢
    have := p.raw_pos
    omega
  have he := ht.2 W h₁ (hw _ ht.1 0 (reach_pos p)) hs
  have hh := head_space w.trail h₁ hw (hn'.trans hd.le)
  have hL : Held D W (p.d+reach p) (routeProduct p.b) := by
    have hp : Held D W (p.d+reach p) (segmentP p) := fun _ _ => hs _
    apply (hh.mul hp (i := p.d) (j := p.raw) (fun _ hx _ hy => head_agree w.trail hx hy)
      (fun _ hx _ hy => p.raw_agree hx hy) (by omega)).congr
    intro x hx
    rw [route_segment hx p];exact Agree.refl _ _
  have hE : Held D W (p.d+reach p) (markRow p.b) := by
    apply ((he.mono (by omega : p.d+reach p ≤ p.d+p.raw)).add hL).congr
    intro x _
    rw [errorMark,sub_add_cancel];exact Agree.refl _ _
  rw [signal_level]
  exact hE _ (by have : reach p ≤ p.d-p.raw := min_le_left ..;omega)

theorem data (ht : Supplies p D T) :
    TestData k p.raw (reach p) (track D (signal p)) (track D T) (track D (probe p G)) := by
  have hu : Observable a k l h (signal p) := observe w.trail
  have hz : Observable a k l h (probe p G) := w.observable
  have hv := ht.1
  refine ⟨reach_pos p,reach_le p,below_k w.trail,?_,
    balance D (hu.first q),balance D (hv.first q),balance D (hz.first q),
    pairing D (hu.joint q hu),pairing D (hu.joint q hv),pairing D (hv.joint q hv),
    pairing D (hz.joint q hu),pairing D (hz.joint q hv),pairing D (hz.joint q hz),?_,?_,?_⟩
  · rw [w.probe_zero D];exact varying_residue p D
  · rw [w.probe_zero D];exact fun _ hi => w.probe_early D hi
  · rw [w.probe_zero D]
    exact fun _ hc => w.probe_control ht hc
  rw [w.probe_zero D]
  exact fun hn _ hi => w.long_tests ht hn hi

theorem match_residues : l.map p.α = h.map p.α := by
  obtain ⟨D⟩ := has_deck q.toPair
  obtain ⟨_,ht⟩ := supply w.trail D
  exact (w.data ht).matched D (w.probe_zero D)

end Quiet

theorem raw_disjoint (tr : Trail q true p) (hd : p.disjoint) (ha : 2*(p.b+p.raw)<a) :
    Proceed p := by
  by_contra hn
  obtain ⟨_,w⟩ := quiet tr ha hn
  exact w.disjoint_contra hd w.match_residues

/-- At the initial disjoint record, the next variation is no later
than the first differing original weight. -/
theorem rawfirst (p : Record q) (hb : p.b = k) (ha : 2*(k+p.raw)<a) :
    Proceed p := by
  have hd : p.disjoint := by
    rw [Record.disjoint,Record.seg,hb]
    exact fun _ hx _ hy => q.first_disjoint hx hy
  exact raw_disjoint (.initial p hb) hd (by rwa [hb])

/-- The same spacing improvement at any subsequent disjoint record.
No disjointness is needed for the intervening records. -/
theorem rawlater (tr : Trail q true p) (hd : p.disjoint) (ha : 2*(p.b+p.raw)<a) :
    Proceed p := raw_disjoint tr hd ha

end StanleyM3.Three

