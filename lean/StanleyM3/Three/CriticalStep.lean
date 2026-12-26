module
public import StanleyM3.Three.Negative
public import StanleyM3.Three.AllComplete

/-! Recovering the original spacing after the first variation.
The new original weight is at most σ directly from the leading
coefficient of the new mark. -/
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

theorem step_tight (tr : Trail q true P) (hd : P.disjoint)
    (hn : P.Next e) (ha : 2*(P.b+e)<a) : e ≤ P.raw := by
  by_contra! he
  obtain ⟨i,hi,h⟩ := raw_disjoint tr hd (by omega)
  exact h.vary (hn.before i (hi.trans_lt he))

theorem step_with (tr : Trail q true P) (hd : P.disjoint)
    (hn : P.Next e) (ha : 2*(P.b+e)<a) :
    ∃ Q : Record q, Step P Q ∧ Q.b=P.b+e ∧
      ∀ x ∈ l+h, ∀ y ∈ l+h, Q.seg x = Q.seg y ↔ P.new e x = P.new e y := by
  obtain ⟨Q,hb,_,hc⟩ := hn.extend ha
  exact ⟨Q,⟨tr,by rwa [hb,Nat.add_sub_cancel_left],by rw [hb,Nat.add_sub_cancel_left]
                                                      exact step_tight tr hd hn ha⟩,hb,hc⟩

structure Junction (P Q : Record q) (D : Deck 3 l h) : Prop where
  step : Step P Q
  first : P.b=k
  tight : Q.b=P.b+P.raw
  length : 2*Q.raw<P.raw
  space : P.raw+Q.raw+2≤P.d
  room : 2*(Q.b+Q.raw)<a
  paired : Q.matched
  index : Index (P.new P.raw) l h D.left D.right
  nz : ∀ i, P.α (D.left i) ≠ P.α (D.right i)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem raw_eq : P.raw=e := by
  have hv := T.critroom.2.2.2
  have he := step_tight T.trail T.disjoint T.next (by rw [T.initial];omega)
  exact le_antisymm (P.raw_le.trans_eq T.critical.1.symm) he

theorem raw_ne (i : Fin 3) : P.α (D.left i) ≠ P.α (D.right i) := by
  intro he
  apply T.D_ne i
  apply sub_eq_zero.mpr
  rw [Record.α,T.raw_eq,T.critical.1] at he
  exact congrArg HFT.High.barR he

theorem new_raw (hs : Step P Q) (hb : Q.b=P.b+e) : Q.raw ≤ σ := by
  by_contra! hn
  have he := geom_close (mark_agree hs.trail (T.index.left_all 1) (T.index.left_all 0))
  have h₁ := (T.leading_B 1).2
  rw [T.subsequent (T.index.left_all 1),T.subsequent (T.index.left_all 0)] at h₁
  rw [hb] at he
  exact T.xi_ne (by decide : (1:Fin 3) ≠ 0)
    (h₁.symm.trans (X_pow_dvd_iff.mp he _ hn))

theorem junction (h₀ : l.map (P.new e) = h.map (P.new e)) (h₁ : (l.map (P.new e)).Nodup) : ∃ Q, Junction P Q D := by
  obtain ⟨he,_,hd,ha⟩ := T.critroom
  have hk := T.initial
  obtain ⟨Q,hs,hb,hc⟩ := step_with T.trail T.disjoint T.next (by omega)
  have hr := T.new_raw hs hb
  have ht := T.raw_eq
  have ix := T.index
  rw [← ht] at ix
  refine ⟨Q,hs,hk,by omega,by omega,by omega,by omega,?_,ix,T.raw_ne⟩
  exact transfer_match (fun _ hx _ hy => (hc _ hx _ hy).symm) h₀ h₁

end TripleFrame
end StanleyM3.Three
