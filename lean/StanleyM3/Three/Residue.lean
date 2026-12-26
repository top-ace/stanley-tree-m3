module
public import StanleyM3.Three.OnTerm

/-! The first differing coefficient among the corrected local
slopes, and reversal of the two branch lists. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open scoped Classical

def newHead (P : Record q) (e σ : ℕ) (x : RTree) := (P.corrected e x).coeff σ

structure Change (P : Record q) (e σ : ℕ) : Prop where
  pos : 0 < σ
  high : σ+2 ≤ e
  before : ∀ x ∈ l+h, ∀ y ∈ l+h, Close σ (P.corrected e y) (P.corrected e x)
  varies : ¬Common (l+h) (newHead P e σ)

theorem Frame.change (H : Frame P e r z) : ∃ σ, Change P e σ := by
  have he : ∃ n, n < e-1 ∧ ¬Common (l+h) (newHead P e n) := by
    by_contra! hn
    apply H.next.label_varies H.trail H.room.outer
    intro x hx y hy
    by_contra hh
    exact H.next.contact_range H.trail H.room.outer hy hx
      (mt (H.next.label_iff H.trail H.room.outer hy hx).mpr hh)
      (Close.of_coeff fun i hi => hn i hi _ hx _ hy)
  let σ := Nat.find he
  obtain ⟨hσ,hv⟩ := Nat.find_spec he
  change σ < e-1 at hσ
  refine ⟨σ,?_,by omega,?_,hv⟩
  · by_contra! hz
    apply hv
    intro x hx y hy
    change newHead P e σ x = newHead P e σ y
    rw [newHead,newHead,Nat.eq_zero_of_le_zero hz,H.next.corrected_zero H.room.outer hx,
      H.next.corrected_zero H.room.outer hy]
  intro x hx y hy
  apply Close.of_coeff
  intro j hj
  have hu : Common (l+h) (newHead P e j) :=
    not_not.mp fun hh => Nat.find_min he hj ⟨by omega,hh⟩
  exact hu _ hy _ hx

theorem Change.jump (C : Change P e σ) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (he : newHead P e σ x ≠ newHead P e σ y) : NewJump P e x y σ := by
  refine ⟨hx,hy,C.pos,C.high,C.before _ hx _ hy,?_⟩
  rw [coeff_sub]
  exact sub_ne_zero.mpr he.symm

theorem Change.le (C : Change P e σ) (J : NewJump P e x y n) : σ ≤ n :=
  le_of_not_gt fun hi => J.hit (X_pow_dvd_iff.mp (C.before _ J.left _ J.right) _ hi)

def opposite (P : Record q) : Record q.swap :=
  ⟨P.b,P.d,P.raw,P.geo,P.lower,P.half,P.size,by rw [add_comm];exact P.cut,
    by rw [add_comm];exact P.vary,P.raw_pos,P.raw_le,P.geo_le,
    by rw [add_comm];exact P.raw_common,by rw [add_comm];exact P.geo_common,
    by rw [add_comm];exact P.raw_change,by rw [add_comm];exact P.geo_change⟩

theorem next_opposite (J : P.Next e) : (opposite P).Next e := by
  refine ⟨J.pos,J.bounded,J.inner,?_,?_⟩
  · rw [add_comm h l];exact J.before
  rw [add_comm h l];exact J.vary

theorem trail_opposite (tr : Trail q true P) : Trail q.swap true (opposite P) := by
  induction tr with
  | initial P h => exact .initial _ h
  | step old adj hs ih => exact .step ih (next_opposite adj) hs

theorem Frame.opposite (H : Frame P e r z) : Frame (Three.opposite P) e r z :=
  ⟨trail_opposite H.trail,fun _ hy _ hx => (H.disjoint _ hx _ hy).symm,
    next_opposite H.next,H.newSize,H.oldSize⟩

theorem Change.opposite (C : Change P e σ) : Change (Three.opposite P) e σ := by
  refine ⟨C.pos,C.high,?_,?_⟩
  · rw [add_comm h l]; exact C.before
  rw [add_comm h l]; exact C.varies

end StanleyM3.Three

