module
public import StanleyM3.Three.PairedEquations

/-! Products with the base or with the previous mark are already
known for every generated column, prior to quadratic elimination. -/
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

variable {Y L : RTree → Series}

abbrev SpanMarks (r a : ℕ) (l h : Multiset RTree) :=
  Generated (l+h) sourceQ (Icc r a) deriv

structure Tests (l h : Multiset RTree) (w z : ℕ) (Y : RTree → Series) : Prop where
  single : X^(w+1) ∣ bracket l h Y
  base : X^(w+1) ∣ bracket l h (fun x => sourceQ x*Y x)
  old : X^(w+1) ∣ bracket l h (fun x => deriv z x*Y x)

theorem OnCase.tests (V : OnCase q r z (Icc r a) x w G N δ)
    (hY : SpanMarks r a l h Y) : Tests l h w z Y := by
  induction hY with
  | base => exact ⟨V.force_base,V.force_square,V.force_single V.prev⟩
  | one =>
    refine ⟨by rw [constant_bracket q];exact dvd_zero _,?_,?_⟩
    · simpa using V.force_base
    simpa using V.force_slope V.prev
  | slope i hi =>
    refine ⟨V.force_slope hi,?_,V.force_old hi⟩
    simpa only [mul_comm] using V.force_single hi
  | scale c h ih =>
    refine ⟨?_,?_,?_⟩
    · rw [bracket_mul];exact dvd_mul_of_dvd_right ih.single _
    · simp only [mul_left_comm (sourceQ _) c,bracket_mul]
      exact dvd_mul_of_dvd_right ih.base _
    simp only [mul_left_comm (deriv z _) c,bracket_mul]
    exact dvd_mul_of_dvd_right ih.old _
  | add h h' ih ih' =>
    constructor <;> simp only [mul_add,Disjoint.bracket_add]
    · exact dvd_add ih.single ih'.single
    · exact dvd_add ih.base ih'.base
    exact dvd_add ih.old ih'.old
  | congr h he ih =>
    refine ⟨?_,?_,?_⟩
    · rw [← bracket_eq he];exact ih.single
    · exact (bracket_eq (fun x hx => congrArg (sourceQ x * ·) (he x hx))) ▸ ih.base
    exact (bracket_eq (fun x hx => congrArg (deriv z x * ·) (he x hx))) ▸ ih.old

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem path_linear :
    ∃ L, SpanMarks r a l h L ∧ ∀ x ∈ l+h, Close (P.d+e) (L x) (P.L x) := by
  apply T.next.affpath T.initial
  intro i hi
  rw [mem_Icc,T.newSize]
  omega

theorem paired_tests (hY : SpanMarks r a l h Y)
    (hclose : ∀ i, X^(w+1-P.geo) ∣ pairedDiff D Y i) :
    Against (w+1) (pairedDiff D sourceQ) (leftVals D Y) ∧
    Against (w+1) (pairedDiff D (deriv z)) (leftVals D Y) := by
  have hh := T.row.tests hY
  refine ⟨paired_short (U := sourceQ (D.left 0)) hh.single ?_ hclose hh.base,
    paired_short (U := deriv z (D.left 0)) hh.single ?_ hclose hh.old⟩
  · intro i
    exact (q.close_Q (T.index.right_all i) (T.index.left_all 0)).mono T.trail.geo_lt.le
  intro i
  rw [T.prev (T.index.left_all 0),T.prev (T.index.right_all i)]
  exact P.slope_agree T.trail (T.index.right_all i) (T.index.left_all 0)

end TripleFrame

end StanleyM3.Three

