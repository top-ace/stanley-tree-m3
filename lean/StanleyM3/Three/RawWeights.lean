module
public import StanleyM3.Three.RawBridge

/-! A constant annihilating row. The paired difference of the new
normalized mark is zero for at least as many layers as the next
segment can use. The square moment gives the sharper precision for
that mark itself. -/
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
variable {f g : RTree → R[X]}

abbrev rawRow (P : Record q) (D : Deck 3 l h) := fun i => C (dRow P D i)
abbrev rawHead (P : Record q) (D : Deck 3 l h) := leftVals D (original P)

theorem Against.exchange {K : Type} [CommRing K] {F G : Trio K[X]}
    (h : Against n F G) : Against n G F := by simpa only [Against,mul_comm] using h

theorem measured_pair {q : Alpha a 3 s c k l h u v} (h₁ : Observable a k l h f)
    (h₂ : Observable a k l h g) (hn : n ≤ k) (hh : ∀ i, X^n ∣ pairedDiff D g i) :
    Against n (pairedDiff D f) (leftVals D g) :=
  paired_short (d:=0) (U:=0) (mono_dvd (h₂.first q) hn) (fun i => by simp)
    (fun i => by rw [Nat.sub_zero];exact hh i) (mono_dvd (h₁.joint q h₂) hn)

theorem measured_square {q : Alpha a 3 s c k l h u v} (h₁ : Observable a k l h f)
    (hn : n ≤ k) (hh : ∀ i, X^d ∣ pairedDiff D f i) (hd : n≤d+d) :
    Against n (pairedDiff D f) (leftVals D f) := by
  have he := mono_dvd (h₁.joint q h₁) hn
  rw [← paired_sum D] at he
  have hs : X^n ∣ ∑ i, pairedDiff D f i * pairedDiff D f i :=
    dvd_sum (fun i _ => mono_dvd (x_order (hh i) (hh i)) hd)
  apply cancel_two
  rw [mul_sum]
  apply dvd_trans (dvd_add he hs)
  rw [← sum_add_distrib]
  exact dvd_of_eq (sum_congr rfl fun i _ => by unfold pairedDiff leftVals;ring)

namespace Junction
variable (J : Junction P Q D)
include J

theorem early (i : Fin 3) :
    X^(P.raw-Q.raw) ∣ pairedDiff D (original Q) i := by
  have he := (J.identity i).mono (Nat.le_add_right P.raw Q.raw)
  have hh := he.dvd (dvd_mul_right _ _)
  apply cancel_x (n:=Q.raw)
  rw [Nat.add_sub_of_le (by have := J.length;omega : Q.raw ≤ P.raw)]
  exact hh

theorem weight (hf : Observable a k l h f) :
    Against Q.raw (pairedDiff D f) (rawHead Q D) :=
  measured_pair (q:=q) hf (observe J.step.trail) (below_k J.step.trail).le
    (fun i => mono_dvd (J.early i) (by have := J.length;omega))

theorem row_sum : ∑ i, dRow P D i=0 := by
  have hp : X^k ∣ bracket l h (original P) := (observe J.step.old).first q
  have hh := X_pow_dvd_iff.mp hp 0 q.positive
  rw [← paired_sum D,finsetSum_coeff] at hh
  exact (sum_congr rfl (g := fun i => (pairedDiff D (original P) i).coeff 0)
    (fun i _ => (signal_head J.step.old (J.index.left_all i) (J.index.right_all i)).symm)).trans hh

theorem fixed_weight : Against Q.raw (rawRow P D) (rawHead Q D) := by
  have hs : Against P.raw (pairedDiff D (original Q)) (rawHead Q D) :=
    measured_square (q:=q) (observe J.step.trail) (below_k J.step.old).le J.early
      (by have := J.length;omega)
  let L := hostSlope P (D.left 0)
  let C₀ := unitPath P (D.left 0)
  let Z (i) := L*pairedDiff D (original P) i-C₀*rawRow P D i
  have hu : Against (P.raw+Q.raw) (rawHead Q D)
      (fun i => X^Q.raw*pairedDiff D (original Q) i) := by
    rw [Nat.add_comm]
    unfold Against
    simp only [mul_assoc,← mul_sum]
    exact x_order (dvd_refl _) hs.exchange
  have hh : Against (P.raw+Q.raw) (rawHead Q D) (fun i => X^P.raw*Z i) :=
    hu.same fun i => (J.identity i).symm
  have he := Against.remove (Nat.le_add_right P.raw Q.raw) hh
  rw [Nat.add_sub_cancel_left] at he
  have hp : Against Q.raw (rawHead Q D) (fun i => L*pairedDiff D (original P) i) :=
    (J.weight (observe J.step.old)).exchange.scale L
  have ht := hp.minus he
  simp only [Z,sub_sub_cancel] at ht
  exact (ht.unscale (show C₀.coeff 0 ≠ 0 from (one_path P (D.left 0)).trans_ne one_ne_zero)).exchange

end Junction
end StanleyM3.Three
