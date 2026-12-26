module
public import StanleyM3.Three.CriticalStep

/-! First differences before the geometric specialization. The
upper tree in each pair is identical. The variation of its host
contributes exactly the negative of the earlier initial layer. -/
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

def original (P : Record q) := columnAt P.raw (markRow P.b)
def unitPath (P : Record q) (x : RTree) := wt (routeProduct P.b x)
def hostSlope (P : Record q) (x : RTree) := wt (E (bottom P.b x) P.raw)
def dRow (P : Record q) (D : Deck 3 l h) (i : Fin 3) := P.α (D.left i) - P.α (D.right i)

theorem one_path (P : Record q) (x : RTree) : (unitPath P x).coeff 0=1 := route_zero ..

theorem signal_head (ht : Trail q true P) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (original P x-original P y).coeff 0 = P.α x-P.α y := by
  rw [original,columnAt,columnAt,coeff_sub,tail_coeff,tail_coeff,add_zero,
    mark_route P hx _ P.raw_lt,mark_route P hy _ P.raw_lt,route_lead ht hx hy]

theorem old_restore (ht : Trail q true P) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    wt (markRow P.b x)-wt (markRow P.b y) = X^P.raw*(original P x-original P y) :=
  restore_tail (mark_agree ht hx hy)

namespace Junction
variable (J : Junction P Q D)
include J

theorem next : P.Next P.raw := by
  have h := J.step.next
  rwa [J.tight,Nat.add_sub_cancel_left] at h

theorem high : P.b + (P.b+P.raw) < a := by have := J.room;have := J.tight;omega

theorem local_pair (i : Fin 3) :
    hostSlope P (D.left i) - hostSlope P (D.right i) =
      -(X^P.raw * C (dRow P D i)) := by
  have hx := J.index.left_all i
  have hy := J.index.right_all i
  have hs : SameThrough (bottom P.b (D.left i)) (bottom P.b (D.right i)) (P.raw-1) := J.next.through hx hy
  have hh := hs.first_eq P.raw_pos (by rw [bottom,P.lower_order hx];exact J.next.inner)
    (bottom_agree J.step.old hx hy)
  have he : code (bottom P.b (D.left i)) P.raw = code (bottom P.b (D.right i)) P.raw :=
    code_eq_iff.mpr ⟨iff_of_true (J.next.actual J.high.le hx) (J.next.actual J.high.le hy),
      fun _ => (J.index.paired i).symm⟩
  rw [show extra _ _ = _ from extra_eq he,sub_self,add_zero,
    bottom_lead J.step.old hx hy] at hh
  have ht : Pure P.raw (dRow P D i) := by
    rw [dRow,Pure,map_sub,alpha_weight,alpha_weight,map_sub,sub_mul]
  rw [hostSlope,hostSlope,← map_sub,hh,map_neg,show P.α _ - P.α _ = dRow P D i from rfl,ht,mul_comm]

theorem raw_return (hx : x ∈ l+h) :
    Close (P.d+P.raw) (wt (markRow Q.b x)) (unitPath P x * hostSlope P x) := by
  rw [J.tight,unitPath,hostSlope,← map_mul]
  exact close_wt (return_mark P hx J.high)

theorem local_common (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close Q.raw (hostSlope P x) (hostSlope P y) := by
  have h := J.length
  have hl := close_wt (mark_agree J.step.trail hx hy)
  have hh := (((J.raw_return hx).symm.mono (by omega : Q.raw ≤ _)).trans hl).trans
    ((J.raw_return hy).mono (by omega))
  exact hh.left_cancel ((close_wt (route_agree J.step.old hx hy)).mono (by omega))
    ((one_path ..).trans_ne one_ne_zero)

theorem raw_path (i : Fin 3) :
    Close (P.raw+Q.raw) (pairedDiff D (unitPath P) i)
      (X^P.raw*pairedDiff D (original P) i) := by
  have hx := J.index.left_all i
  have hy := J.index.right_all i
  rw [pairedDiff,pairedDiff,← old_restore J.step.old hx hy]
  exact (((close_wt (mark_route P hx)).sub (close_wt (mark_route P hy))).symm.mono
    (by have := J.space;omega))

theorem identity (i : Fin 3) :
    Close (P.raw+Q.raw) (X^Q.raw * pairedDiff D (original Q) i)
      (X^P.raw * (hostSlope P (D.left 0)*pairedDiff D (original P) i -
        unitPath P (D.left 0)*C (dRow P D i))) := by
  have hx := J.index.left_all i
  have hy := J.index.right_all i
  have hz := J.index.left_all 0
  have hm := J.length
  rw [pairedDiff,← old_restore J.step.trail hx hy]
  apply (((J.raw_return hx).sub (J.raw_return hy)).mono (by have := J.space;omega)).trans
  have hf := J.raw_path i
  have hg := (J.local_common hx hz).times
    (dvd_mul_right (X^P.raw) (pairedDiff D (original P) i))
  rw [add_comm Q.raw] at hg
  have hl := ((close_wt (route_agree J.step.old hy hz)).mono
    (show Q.raw≤P.raw by omega)).times (dvd_mul_right (X^P.raw) (C (dRow P D i)))
  rw [add_comm Q.raw] at hl
  have hu := (((hf.mul_left (hostSlope P (D.left i))).trans hg).sub hl)
  rw [pairedDiff,unitPath,unitPath] at hu
  unfold unitPath
  have hq := J.local_pair i
  rw [sub_eq_iff_eq_add] at hq
  convert hu using 1
  · rw [hq];ring
  ring

end Junction
end StanleyM3.Three
