module
public import StanleyM3.Three.CriticalMoments

/-! A centered square supplies the critical sign directly. In the
mixed and last terms the path factor may be replaced by its common
prefix. The variation of its first square term is retained. -/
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
variable {L : RTree → Series} {U V W R₀ b₁ : Series}

theorem x_order {K : Type} [CommRing K] {A B : K[X]} (h : X^i ∣ A) (g : X^j ∣ B) :
    X^(i+j) ∣ A*B := by rw [pow_add];exact mul_dvd_mul h g

theorem at_head {K : Type} [CommRing K] {A : K[X]} {c : K} (h : X^i ∣ A)
    (hc : A.coeff i = c) : Close (i+1) A (C c*X^i) :=
  (Close.of_dvd h (dvd_mul_left _ _)).inc (by rw [hc,coeff_C_mul_X_pow,ite_eq_left rfl])

theorem pair_square (hu : Close e U V) (hs : X^σ ∣ W) (hd : X^e ∣ R₀) (he : σ<e) :
    Close (e+2*σ+1) ((U*(W-R₀))^2)
      (U^2*W^2 + V^2*(R₀^2-2*R₀*W)) := by
  rw [Close,show (U*(W-R₀))^2 - (U^2*W^2 + V^2*(R₀^2-2*R₀*W)) =
    (U^2-V^2)*(R₀^2-2*R₀*W) by ring]
  have hh : X^(e+σ) ∣ R₀^2-2*R₀*W := by
    rw [sq]
    exact dvd_sub (x_order hd (mono_dvd hd he.le)) (x_order (dvd_mul_of_dvd_right hd _) hs)
  exact mono_dvd (x_order (hu.pow 2) hh) (by omega)

theorem square_accuracy (hh : Close d U V) (hd : X^i ∣ V) (hi : i ≤ d) :
    Close (d+i) (U^2) (V^2) := by
  have hu := (hh.mono hi).dvd hd
  rw [Close,sq_sub_sq,mul_comm]
  exact x_order hh (dvd_add hu hd)

def centeredB (P : Record q) (e r : ℕ) (D : Deck 3 l h) (L : RTree → Series) (x : RTree) :=
  deriv r x - curves P e D 0 * L x

def pathSquare (P : Record q) (e : ℕ) (D : Deck 3 l h) (i : Fin 3) (x : RTree) :=
  (P.L x)^2 * (variation P e D i)^2 +
    (P.L (D.left 0))^2 * ((X^e*C (P.γ x))^2-2*(X^e*C (P.γ x))*variation P e D i)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem centered_approx (hc : recover P e L) (hx : x ∈ l+h) (i : Fin 3)
    (hi : P.corrected e x = curves P e D i) :
    Close (P.d+e) (centeredB P e r D L x)
      (P.L x * (variation P e D i-X^e*C (P.γ x))) := by
  rw [centeredB,T.subsequent hx]
  have he := (P.corrected_transfer hx T.room.outer).sub ((hc _ hx).mul_left (curves P e D 0))
  rw [hi,Record.defect,ite_eq_left T.critical.1] at he
  convert he using 1
  unfold variation
  ring

theorem square_change (hc : recover P e L) (hx : x ∈ l+h) (i : Fin 3)
    (hi : P.corrected e x = curves P e D i) :
    Close (w+1) (centeredB P e r D L x ^ 2) (pathSquare P e D i x) := by
  have ht := T.crit_order
  have hs := T.first.high
  have he := T.next.bounded
  have hd := P.geo_lt
  have hp := T.S_low i
  have hu := T.centered_approx hc hx i hi
  refine (square_accuracy hu (dvd_mul_of_dvd_right
    (dvd_sub hp (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : σ ≤ e)) _)) _) (by omega)).mono
    (show w+1 ≤ _ by omega) |>.trans ?_
  rw [ht]
  exact pair_square (T.L_common hx (T.index.left_all 0)) hp (dvd_mul_right _ _) (by omega)

theorem square_test :
    X^(w+1) ∣ ∑ i, (pathSquare P e D i (D.left i)-pathSquare P e D i (D.right i)) := by
  obtain ⟨L,hL,hc⟩ := T.path_linear
  have hu := T.square (show SpanMarks r a l h (centeredB P e r D L) from
    (Generated.slope _ T.band.mem).sub (Generated.scale _ hL))
  rw [← paired_sum D] at hu
  refine Close.dvd (Close.sum univ ?_) hu
  intro i _
  exact ((T.square_change hc (T.index.left_all i) i rfl).sub
    (T.square_change hc (T.index.right_all i) i (T.same_name i))).symm

end TripleFrame

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem head_square (i : Fin 3) :
    Close (w+1)
      ((variation P e D i)^2 * ((P.L (D.left i))^2-(P.L (D.right i))^2))
      (C (2 * ((xi P e σ D i)^2 * leadD P D i)) * X^w) := by
  have hl := T.L_common (T.index.left_all i) (T.index.right_all i)
  have hs := T.S_low i
  have ht := x_order hs hs
  rw [← sq] at ht
  have hw : w=σ+σ+e := by have := T.crit_order;omega
  rw [hw]
  apply at_head (x_order ht (hl.pow 2))
  have hd := T.L_lead i
  rw [pairedDiff,coeff_sub] at hd
  rw [coeff_cross ht (hl.pow 2),coeff_sub,
    pow_edge hl (path_zero ..) (path_zero ..),hd,show (variation P e D i)^2 =
      variation P e D i*variation P e D i from sq _,coeff_cross hs hs,xi]
  push_cast
  ring

theorem square_front :
    Close (w+1) (∑ i, (variation P e D i)^2 *
      ((P.L (D.left i))^2-(P.L (D.right i))^2)) (C (2*read z G)*X^w) := by
  have hh := Close.sum univ (fun i _ => T.head_square i)
  rw [← sum_mul,← map_sum,← mul_sum,T.second_value] at hh
  exact hh

theorem square_back :
    X^(w+1) ∣ ∑ i, ((X^e*C (P.γ (D.left i)))^2-(X^e*C (P.γ (D.right i)))^2) := by
  by_cases he : 2*e≤w
  · have hh := T.old_square he
    rw [← paired_sum D] at hh
    simp only [mul_pow,← mul_sub,← mul_sum,← map_pow,← map_sub,← map_sum]
    unfold pairedDiff at hh
    rw [hh,map_zero,mul_zero];exact dvd_zero _
  apply dvd_sum
  intro i _
  apply dvd_sub <;> rw [mul_pow,← pow_mul] <;>
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

end TripleFrame

end StanleyM3.Three
