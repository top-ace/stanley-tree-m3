module
public import StanleyM3.Three.PairModel

/-! A column separating the other two pairs while its own
within-pair errors do not affect the tested moments. -/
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

def Tester (P : Record q) (e w r : ℕ) (D : Deck 3 l h) (Y : RTree → Series) : Prop :=
  SpanMarks r a l h Y ∧
  (∀ i, X^(w+1-P.geo) ∣ pairedDiff D Y i) ∧
  Close e (Y (D.left 2) - Y (D.left 1)) (deriv r (D.left 2)-deriv r (D.left 1))

def Critical (P : Record q) (e : ℕ) (b₀ : Fin 3 → ℕ) : Prop :=
  e=P.geo ∧ ∀ i, b₀ i=P.geo

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem test_contact (hY : Tester P e w r D Y) :
    let n := distance P e D 1 2
    Close n (Y (D.left 1)) (Y (D.left 2)) ∧
      (Y (D.left 1)-Y (D.left 2)).coeff n ≠ 0 := by
  have J := T.distance_jump (by decide : (1:Fin 3) ≠ 2)
  have hv := T.short 1 2
  have ht := hY.2.2
  exact ⟨Close.symm ((ht.mono hv.le).dvd (T.derivative_of_close J.left J.right hv.le J.close)),
    by rw [← neg_sub,coeff_neg,neg_ne_zero,ht.coeff hv,T.jump_deriv J];exact J.hit⟩

theorem test_paired (hs : SameAt P e D.left D.right) :
    ∃ Y, Tester P e w r D Y := by
  obtain ⟨L,hL,hc⟩ := T.path_linear
  let Z := localNames P e D 0
  refine ⟨fun x => deriv r x-Z*L x,
    (Generated.slope _ T.band.mem).sub (Generated.scale Z hL),?_,?_⟩
  · intro i
    have ht : Close σ (localNames P e D i) Z := by
      have hv := T.first.high
      exact ((name_close _).mono (by omega)).trans
        ((T.first.before _ (T.index.left_all 0) _ (T.index.left_all i)).trans
          ((name_close 0).symm.mono (by omega)))
    have hp := (T.path_center hc i).1
    obtain ⟨hl,hr⟩ := T.path_product hs hc i
    have hu := (hl.sub hr).sub (Close.refl _ (Z*(L (D.left i)-L (D.right i))))
    rw [← mul_sub,← sub_mul] at hu
    have := T.first.high
    have := (T.old i).high
    have := T.error_bound i
    unfold pairedDiff
    rw [sub_sub_sub_comm,← mul_sub]
    refine (hu.mono (by omega)).dvd (mono_dvd (n:=σ+b₀ i) ?_ (by omega))
    rw [pow_add];exact mul_dvd_mul ht hp
  have hv : Close e (L (D.left 2)) (L (D.left 1)) := by
    refine ((hc _ (T.index.left_all 2)).mono (by omega)).trans ?_
    exact ((P.current T.trail.prior (T.index.left_all 2) (T.index.left_all 1)).product.mono
      T.next.bounded).trans ((hc _ (T.index.left_all 1)).symm.mono (by omega))
  rw [sub_sub_sub_comm,Close,sub_right_comm,sub_self,zero_sub,dvd_neg]
  exact hv.mul_left Z

theorem critical_cancel (hc : Critical P e b₀) (i : Fin 3) :
    X^(P.geo+1) ∣ pairedDiff D (deriv r) i := by
  have J := T.old i
  have hs := T.same_name i
  have he := J.B_head T.trail T.room T.next.pos hs
  rw [T.next.corrected_zero T.room.outer J.left,ite_eq_left ⟨hc.1,hc.2 i⟩,sub_self,mul_zero] at he
  rw [pairedDiff,T.subsequent J.left,T.subsequent J.right,← hc.2 i]
  exact Close.symm (lift_dvd (J.B_close T.trail T.room hs) he)

theorem test_critical (hc : Critical P e b₀) (hw : w < 2*P.geo) :
    Tester P e w r D (deriv r) :=
  ⟨Generated.slope _ T.band.mem,fun i => mono_dvd (T.critical_cancel hc i) (by omega),Close.refl ..⟩

end TripleFrame

end StanleyM3.Three

