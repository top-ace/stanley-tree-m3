module
public import StanleyM3.Three.Plus

/-! Every earlier column common below e annihilates the centered
variations at full precision, after multiplication by the common
path unit. Use this for both the slope and the path itself. -/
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
variable {L : RTree → Series}

theorem weaken_against {K : Type} [CommRing K] {F G W : Trio K[X]}
    (hh : Against n W F) (hw : ∀ i, X^e ∣ W i) (he : n≤e+d) (hc : ∀ i, Close d (G i) (F i)) :
    Against n W G := by
  apply Close.dvd (G := ∑ i, F i * W i) _ hh
  apply Close.sum
  intro i _
  exact ((hc i).times (hw i)).mono (by omega)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem against_B (hL : SpanMarks r a l h L)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, Close e (L x) (L y)) :
    Against (w+1) (pairedDiff D L) (variation P e D) := by
  have hv := T.short_weight
  have hB : SpanMarks r a l h (deriv r) := Generated.slope _ T.band.mem
  have he := T.critical.1
  have ht := paired_short (D:=D) (U := L (D.left 0)) (T.row.force_slope T.band.mem)
    (fun i => hc _ (T.index.right_all i) _ (T.index.left_all 0))
    (fun i => mono_dvd (T.critical_cancel T.critical i) (by omega)) (T.joint hL hB)
  have hp := paired_unit D (T.row.tests hL).single
  have hu (i) : X^e ∣ pairedDiff D L i := hc _ (T.index.left_all i) _ (T.index.right_all i)
  have hh : Against (w+1) (pairedDiff D L)
      (fun i => P.L (D.left 0)*variation P e D i) := by
    apply weaken_against (d:=e) (ht.minus (hp.constant (deriv r (D.left 0)))) hu (by omega)
    intro i
    rw [leftVals,T.subsequent (T.index.left_all i),T.subsequent (T.index.left_all 0)]
    exact (B_difference T.trail T.room T.next.bounded
      (T.index.left_all 0) (T.index.left_all i)).symm
  exact Against.unscale ((path_zero ..).trans_ne one_ne_zero) hh

theorem against_E : Against (w+1) (pairedDiff D (deriv z)) (variation P e D) :=
  T.against_B (.slope _ T.band.prev) (fun _ hx _ hy => T.earlier_agree hx hy)

theorem against_L : Against (w+1) (pairedDiff D P.L) (variation P e D) := by
  obtain ⟨L,hL,hc⟩ := T.path_linear
  have hh (x) (hx : x ∈ l+h) := (hc _ hx).mono (Nat.le_add_left e P.d)
  have hu := T.against_B hL (fun _ hx _ hy =>
    ((hh _ hx).trans (T.L_common hx hy)).trans (hh _ hy).symm)
  have he : w+1 ≤ P.d+e := by
    have := T.short_weight;have := T.next.bounded;have := P.geo_lt;omega
  refine Close.dvd (G := ∑ i, variation P e D i * pairedDiff D L i) ?_ hu
  exact Close.sum _ (fun i _ => (((hc _ (T.index.left_all i)).sub (hc _ (T.index.right_all i))).symm.mono he).mul_left _)

theorem path_constant : ∃ C : Series, C.coeff 0 = 1 ∧
    ∀ x ∈ l+h, P.L x = C*P.Rseg x := by
  refine ⟨pathProd (D.left 0) (P.b-P.d),path_zero ..,fun x hx => ?_⟩
  rw [Record.L,P.current_path hx,pathProd,Path.product,
    Record.initial_route T.initial hx (T.index.left_all 0)]
  rfl

theorem against_R : Against (w+1) (pairedDiff D P.Rseg) (variation P e D) := by
  obtain ⟨C,hC,hL⟩ := T.path_constant
  refine Against.unscale (hC.trans_ne one_ne_zero) ?_
  have he : pairedDiff D P.L = (fun i => C * pairedDiff D P.Rseg i) := by
    funext i;rw [pairedDiff,pairedDiff,hL _ (T.index.left_all _),hL _ (T.index.right_all _),mul_sub]
  have hh := T.against_L
  rw [he,Against] at hh
  simpa only [Against,mul_left_comm _ C,mul_assoc,← mul_sum] using hh

end TripleFrame
end StanleyM3.Three
