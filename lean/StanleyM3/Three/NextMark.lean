module
public import StanleyM3.Three.RigidTrio

/-! A further raw step can neither differ within a pair nor agree
throughout the pairs. The first alternative violates parity, the
second violates the noncollinearity of omitted profiles. -/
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

def direct (P : Record q) (x : RTree) := wt (markRow P.b x)

def leftSeg (P : Record q) (D : Deck 3 l h) (i : Fin 3) := P.seg (D.left i)
def rightSeg (P : Record q) (D : Deck 3 l h) (i : Fin 3) := P.seg (D.right i)
def commonPath (P : Record q) (D : Deck 3 l h) :=
  wt (routeProduct (P.b-P.d) (D.left 0))

theorem direct_test (U : Record q) : Observable a k l h (direct U) := by
  have ht := Observable.mark q U.half (Nat.zero_le _) (fun _ _ _ _ _ hi => by omega)
  apply ht.congr
  intro z _
  ext i : 2
  rw [columnAt,tail_coeff,zero_add]
  rfl

theorem direct_approx (tr : Trail q true U) (D : Deck 3 l h) (hx : x ∈ l+h) :
    Close U.d (direct U x) (commonPath U D * omission (U.seg x)) := by
  have hh := close_wt (mark_approx tr (x:=D.left 0) (by simp [D.left_mem]) hx)
  rw [map_mul] at hh
  exact hh

theorem direct_pair (tr : Trail q true U) (D : Deck 3 l h) (i : Fin 3) :
    Close U.d (pairedDiff D (direct U) i)
      (commonPath U D * rawGap (leftSeg U D) (rightSeg U D) i) := by
  rw [rawGap,mul_sub]
  exact (direct_approx tr D (x:=D.left i) (by simp [D.left_mem])).sub
    (direct_approx tr D (x:=D.right i) (by simp [D.right_mem]))

theorem left_size (U : Record q) (D : Deck 3 l h) (i : Fin 3) :
    (leftSeg U D i).order=U.d := U.order (by simp [D.left_mem])

theorem right_size (U : Record q) (D : Deck 3 l h) (i : Fin 3) :
    (rightSeg U D i).order=U.d := U.order (by simp [D.right_mem])

theorem common_unit (U : Record q) (D : Deck 3 l h) :
    (commonPath U D).coeff 0 ≠ 0 :=
  (route_zero (U.b-U.d) (D.left 0)).trans_ne one_ne_zero

theorem restrict_poly {f g : R[X]} (hc : Close n f g) (hf : f.natDegree<n) (hg : g.natDegree<n) :
    f=g := by
  ext i : 2
  rcases lt_or_ge i n with hi|hi
  · exact hc.coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi),coeff_eq_zero_of_natDegree_lt (hg.trans_le hi)]

theorem gap_deg (U : Record q) (D : Deck 3 l h) (i : Fin 3) :
    (rawGap (leftSeg U D) (rightSeg U D) i).natDegree < U.d :=
  (natDegree_sub_le ..).trans_lt (max_lt
    ((P_degree _).trans_eq (left_size U D i)) ((P_degree _).trans_eq (right_size U D i)))

namespace Junction
variable (J : Junction P Q D)
include J

theorem next_paired (W : Step Q U) :
    ∀ i, leftSeg U D i=rightSeg U D i := by
  apply no_gap (left_size U D) (right_size U D) (d₀:=dRow P D)
    (fun i => sub_ne_zero.mpr (J.nz i)) J.row_sum
  intro i
  apply restrict_poly _ ((natDegree_C_mul_le ..).trans_lt (gap_deg U D i))
    ((natDegree_C_mul_le ..).trans_lt (gap_deg U D 0))
  apply Close.cancel (A:=commonPath U D) _ (common_unit U D)
  rw [mul_left_comm (commonPath U D),mul_left_comm (commonPath U D) (C (dRow P D i))]
  exact ((direct_pair W.trail D i).symm.mul_left _).trans
    (((J.fixed (direct_test U) i).mono W.descending).trans
      ((direct_pair W.trail D 0).mul_left _))

end Junction

namespace Junction
variable (J : Junction P Q D)
include J

theorem fixed_left (W : Step Q U) :
    ∑ i, omission (leftSeg U D i)*C (dRow P D i) = 0 := by
  have hv (i) : X^U.d ∣ pairedDiff D (direct U) i := by
    have he := direct_pair W.trail D i
    rw [rawGap,J.next_paired W i,sub_self,mul_zero,Close,sub_zero] at he
    exact he
  have ha := J.annihilate (direct_test U) W.descending hv
  have hg : Against U.d (rawRow P D) (fun i => omission (leftSeg U D i)) := by
    apply Against.unscale (common_unit U D)
    exact ha.same (fun i => (direct_approx W.trail D (J.index.left_all i)).symm)
  let Y := ∑ i, omission (leftSeg U D i) * C (dRow P D i)
  have hz : Y.natDegree ≤ U.d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_mul_C_le ..).trans
    have hh := (P_degree _).trans_eq (left_size U D i)
    exact Nat.le_sub_one_of_lt hh
  have hh := U.raw_pos.trans U.raw_lt
  exact restrict_poly (show Close U.d Y 0 by rw [Close,sub_zero];exact hg)
    (hz.trans_lt (by omega)) (by simpa using hh)

theorem impossible_step (W : Step Q U) : False := by
  have hl := no_triple (left_size U D) (d₀:=dRow P D) (fun _ => sub_ne_zero.mpr (J.nz _))
    J.row_sum (J.fixed_left W)
  have hc (x) (hx : x ∈ l+h) : U.seg x=leftSeg U D 0 := by
    obtain ⟨i,rfl⟩ := D.occurs hx
    cases i with
    | inl i => exact hl i
    | inr i => exact (J.next_paired W i).symm.trans (hl i)
  exact U.vary (fun x hx y hy => (hc x hx).trans (hc y hy).symm)

theorem impossible : False := by
  have hb := J.first.symm.trans_lt J.step.lt
  obtain ⟨n,hn,hv⟩ := advance_matched J.step.trail hb J.paired J.room
  obtain ⟨U,hU,_,_⟩ := hv.extend (by have := J.room;omega)
  exact J.impossible_step (U:=U) ⟨J.step.trail,by rwa [hU,Nat.add_sub_cancel_left],by omega⟩

end Junction

/-- Proposition firstthree. At the first variation a shared type
would lead to a matched junction and an impossible further step. -/
theorem firstthree (H : Frame P e r z) (hb : P.b=k) :
    ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y := by
  rcases H.next.alphamatch H.trail H.disjoint H.room.outer with h|⟨he,hn⟩
  · exact h
  obtain ⟨_,_,_,_,_,_,T⟩ := H.triple_frame hb he hn
  obtain ⟨_,J⟩ := T.junction he hn
  exact J.impossible.elim

end StanleyM3.Three
