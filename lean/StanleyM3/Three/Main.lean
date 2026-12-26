module
public import StanleyM3.Three.NextMark

/-! ## Section 7, three branches

Start a journey at the second disjoint record. At each later record
both alternatives give a further step with strictly smaller original
first differing weight. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}

theorem journey_start (q : Alpha a 3 s c k l h u v) :
    ∃ Q : Record q, Journey q Q := by
  obtain ⟨P,hb,hd⟩ := q.initial
  have tr : Trail q true P := .initial _ hb
  obtain ⟨e,hn⟩ := geomnext tr hd
  have H : Frame P e (a-(P.b+e)) (a-P.b) := ⟨tr,hd,hn,rfl,rfl⟩
  have he := firstthree H hb
  obtain ⟨Q,hQ,_,hc⟩ := step_with tr hd hn (H.threecross he)
  refine ⟨Q,.second hQ.trail (hb.symm.trans_lt hQ.lt) ?_⟩
  intro x hx y hy hxy
  exact he x hx y hy ((hc _ (by simp [hx]) _ (by simp [hy])).mp hxy)

theorem disjoint_step (tr : Journey q P) (hd : P.disjoint) :
    ∃ Q, Step P Q ∧ Q.raw<P.raw := by
  obtain ⟨e,hn⟩ := geomnext tr.trail hd
  have H : Frame P e (a-(P.b+e)) (a-P.b) := ⟨tr.trail,hd,hn,rfl,rfl⟩
  have hh : 2*(P.b+e)<a := by
    rcases hn.alphamatch tr.trail hd H.room.outer with he|⟨he,_⟩
    · exact H.threecross he
    exact H.threecrossmatch tr.later he
  obtain ⟨Q,hQ,_,_⟩ := step_with tr.trail hd hn hh
  exact ⟨Q,hQ,Q.raw_lt.trans_le hQ.descending⟩

theorem journey_step (tr : Journey q P) :
    ∃ Q, Step P Q ∧ Q.raw<P.raw :=
  (classify tr.trail tr.later).elim (disjoint_step tr) (matched_step tr)

theorem exactly_three (q : Alpha a 3 s c k l h u v) : False := by
  classical
  have hh : ∃ n, ∃ P : Record q, P.raw=n ∧ Journey q P := by
    obtain ⟨P,hP⟩ := journey_start q
    exact ⟨_,P,rfl,hP⟩
  obtain ⟨P,hP,tr⟩ := Nat.find_spec hh
  obtain ⟨Q,hQ,ht⟩ := journey_step tr
  exact Nat.find_min hh (ht.trans_eq hP) ⟨Q,rfl,.step tr hQ⟩

/-- Corollary three: a disjoint first remainder cannot occur with
three maximal branches. -/
theorem three (q : Alpha a m s c k l h u v) (hm : m=3) : False := by
  subst m; exact exactly_three q

end StanleyM3.Three
