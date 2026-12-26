module
public import StanleyM3.Three.Held

/-! Earlier segments vary late enough that one variable layer at a
time suffices. Recover each segment by cancelling a common unit. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space}

def signal (p : Record q) := columnAt p.raw (markRow p.b)
def Absorbs (a k n : ℕ) (D : Deck 3 l h) (W : Space) :=
  ∀ f, Observable a k l h f → ∀ i < n, track D f i ∈ W

theorem signal_level (p : Record q) (D : Deck 3 l h) (i : ℕ) :
    track D (signal p) i = D.level (markRow p.b) (p.raw+i) := track_level ..

theorem route_initial (p : Record q) (D : Deck 3 l h) (hi : i < p.d) :
    D.level (markRow p.b) i = D.level (routeProduct p.b) i :=
  D.level_congr (fun _ hx => mark_route p hx) hi

theorem initial_segment (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hu : ∀ i < n, track D (signal p) i ∈ W) {r : ℕ} (hr : r ≤ p.d)
    (hn : r ≤ p.raw + n) : Held D W r (segmentP p) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  have hm : Held D W r (markRow p.b) := by
    intro i hi
    by_cases he : i < p.raw
    · exact Same.held (f := markRow p.b) (n := p.raw)
        (fun _ hz _ hy => mark_agree tr hz hy) D h₁ i he
    have hh := hu (i-p.raw) (by omega)
    rwa [signal_level,Nat.add_sub_of_le (by omega)] at hh
  have he := hm.congr (g := fun z => routeProduct (p.b-p.d) x * segmentP p z)
    (fun _ hz => (mark_approx tr hx' hz).mono hr)
  exact fun _ hi => D.cancel_fixed (route_zero ..) he hi

theorem segment_space (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hu : ∀ i < n, track D (signal p) i ∈ W) (hn : p.d ≤ p.raw + n) :
    D.InSpace W (segmentP p) := by
  intro i
  by_cases hi : i < p.d
  · exact initial_segment tr h₁ hu le_rfl hn i hi
  have he : D.level (segmentP p) i = 0 := by
    funext v
    rw [Deck.level,Deck.col_apply,layer,segmentP,coeff_eq_zero_of_natDegree_lt
      ((p.seg (D.tree v)).P_degree.trans_le ((p.order (D.mem v)).trans_le (not_lt.mp hi))),map_zero]
    rfl
  rw [he];exact W.zero_mem

theorem initial_head (p : Record q) (hb : p.b = k) (D : Deck 3 l h) (h₁ : (1:V) ∈ W) :
    D.InSpace W (routeProduct (p.b-p.d)) := by
  apply space_common D h₁
  intro x hx y hy
  rw [routeProduct,routeProduct,Path.product,Path.product,initial_path p hb hx hy]

theorem old_route (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hw : Absorbs a k n D W) (hd : d ≤ p.raw) (hn : n ≤ d) :
    Held D W (d+n) (routeProduct p.b) := by
  induction tr with
  | initial p hb =>
    have tr : Trail q true p := .initial p hb
    have he : Held D W (d+n) (routeProduct (p.b-p.d)) :=
      fun i _ => initial_head p hb D h₁ i
    have hf : Held D W (d+n) (segmentP p) := by
      by_cases h : p.d ≤ d+n
      · exact fun i _ => segment_space tr h₁ (hw _ (observe tr)) (by omega) i
      exact initial_segment tr h₁ (hw _ (observe tr)) (by omega) (by omega)
    apply (he.mul hf (i := p.d) (j := p.raw)
      (fun _ hx _ hy => head_agree tr hx hy) (fun _ hx _ hy => p.raw_agree hx hy)
      (by have := p.raw_lt;omega)).congr
    intro z hz;rw [route_segment hz p];exact Agree.refl _ _
  | @step p z old adj hs ih =>
    have w : Step p z := ⟨old,adj,hs rfl⟩
    obtain ⟨C,_,hc⟩ := w.route_step
    have he : Held D W (d+n) (routeProduct (z.b-z.d)) := by
      apply ((ih (hd.trans (z.raw_lt.le.trans w.descending))).fixed C).congr
      intro x hx; rw [hc x hx];exact Agree.refl _ _
    have hf : Held D W (d+n) (segmentP z) := by
      by_cases h : z.d ≤ d+n
      · exact fun i _ => segment_space w.trail h₁ (hw _ (observe w.trail)) (by omega) i
      exact initial_segment w.trail h₁ (hw _ (observe w.trail)) (by omega) (by omega)
    apply (he.mul hf (i := z.d) (j := z.raw)
      (fun _ hx _ hy => head_agree w.trail hx hy) (fun _ hx _ hy => z.raw_agree hx hy)
      (by have := z.raw_lt;omega)).congr
    intro x hx;rw [route_segment hx z];exact Agree.refl _ _

theorem head_space (tr : Trail q true p) (h₁ : (1:V) ∈ W)
    (hw : Absorbs a k n D W) (hn : n ≤ p.d) :
    Held D W (p.d+n) (routeProduct (p.b-p.d)) := by
  rcases initial_or_step tr with he|⟨z,w⟩
  · exact fun i _ => initial_head p he D h₁ i
  obtain ⟨C,_,hc⟩ := w.route_step
  apply ((old_route w.old h₁ hw w.descending hn).fixed C).congr
  intro x hx;rw [hc _ hx];exact Agree.refl _ _

end StanleyM3.Three

