module
public import StanleyM3.Three.EntryOrder

/-! Off-diagonal factors. Once the first power is removed, the
coefficient of a second mark on the boundary is exactly the constant
coefficient, also when the two marks coincide. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset

structure OffTerm (a r n : ℕ) (F : R) : Prop where
  ne : clearMarks F ≠ 0
  past : ∀ i, r ≤ i → i ≤ a → a < r+i+n → read i F = 0
  edge : ∀ i, r ≤ i → i ≤ a → a = r+i+n → read i F = clearMarks F

structure NewJump (P : Record q) (e : ℕ) (x y : RTree) (n : ℕ) : Prop where
  left : x ∈ l+h
  right : y ∈ l+h
  pos : 0 < n
  high : n+2 ≤ e
  close : Close n (P.corrected e y) (P.corrected e x)
  hit : (P.corrected e y - P.corrected e x).coeff n ≠ 0

namespace Frame
variable (H : Frame P e r z)
include H

theorem jump (hx : x ∈ l+h) (hy : y ∈ l+h) (hne : P.new e x ≠ P.new e y) :
    ∃ n, NewJump P e x y n := by
  obtain ⟨n,hn,hn',hc,hh⟩ := H.next.contact_pos H.trail H.room.outer hx hy
    (mt (H.next.label_iff H.trail H.room.outer hx hy).mp hne.symm)
  exact ⟨n,hx,hy,hn,by omega,hc,hh⟩

theorem jump_deriv (J : NewJump P e x y n) :
    (deriv r y - deriv r x).coeff n = (P.corrected e y-P.corrected e x).coeff n := by
  rw [H.subsequent J.left,H.subsequent J.right,
    (B_difference H.trail H.room H.next.bounded J.left J.right).coeff (by have := J.high;omega),
    left_edge _ _ J.close,Record.L,path_zero,one_mul]

theorem first_read (hF : (free (Icc r a) (y.Q-x.Q)).coeff n = p r*F) :
    clearMarks F = (deriv r y - deriv r x).coeff n := by
  have he := read_free (fun _ => H.band.above) H.band.mem (y.Q-x.Q) n
  rw [hF,read_mul,read_p,ite_eq_left rfl,one_mul,clear_high H.band.big,zero_mul,add_zero,
    slice,map_sub,map_sub] at he
  exact he

theorem second_read (hF : (free (Icc r a) (y.Q-x.Q)).coeff n = p r*F)
    (hi : r ≤ i) (hi' : i ≤ a) :
    read i F + (if i=r then read r F else 0) =
      (Disjoint.mix r i y-Disjoint.mix r i x).coeff n := by
  have he := read2_free (fun _ => H.band.above) (mem_Icc.mpr ⟨hi,hi'⟩) H.band.mem (y.Q-x.Q) n
  have hz : read2 i r (p r) = 0 := by
    simp [read2,read,p]
  rw [hF,read2_mul,hz,zero_mul,zero_add,read_p,ite_eq_left rfl,one_mul,read_p,clear_high H.band.big,
    zero_mul,add_zero,ite_mul,one_mul,zero_mul,slice,map_sub,map_sub,map_sub] at he
  exact he

theorem leading_term (J : NewJump P e x y n) (hF : (free (Icc r a) (y.Q-x.Q)).coeff n = p r*F) :
    OffTerm a r n F := by
  have hn : n < e := by have := J.high;omega
  refine ⟨by rw [H.first_read hF,H.jump_deriv J];exact J.hit,?_,?_⟩
  · intro i hi hi' ha
    have hh := H.second_read hF hi hi'
    have he := H.mixed_equal J.left J.right H.band.mem (mem_Icc.mpr ⟨hi,hi'⟩) hn.le J.close
      (by have := J.pos;omega)
    rw [he,sub_self,coeff_zero] at hh
    by_cases h : i=r
    · rw [h,ite_eq_left rfl,← two_mul,mul_eq_zero] at hh
      exact h.symm ▸ hh.resolve_left (by norm_num)
    rwa [ite_eq_right h,add_zero] at hh
  intro i hi hi' ha
  have hh := H.second_read hF hi hi'
  have hc := H.mixed_close J.left J.right H.band.mem (mem_Icc.mpr ⟨hi,hi'⟩) hn.le J.close
  have := H.band.big
  rw [mix_edge (q.maximal _ J.left) (q.maximal _ J.right) (by omega) (by omega) J.pos
    (by omega) hc,← H.first_read hF] at hh
  rcases hi.eq_or_lt with rfl|hi
  · rw [ite_eq_left rfl,← H.first_read hF,← two_mul,← two_mul] at hh
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0) hh
  rwa [ite_eq_right hi.ne',add_zero,X_pow_dvd_iff.mp (H.middle_all J.left J.right hi hi') _ hn,
    zero_add] at hh

theorem off_term (J : NewJump P e x y n) :
    ∃ F, OffTerm a r n F ∧
      HighCol.At (entries (Icc r a) y-entries (Icc r a) x) n (p r*F) := by
  have hn : n < e := by have := J.high;omega
  obtain ⟨F,hF⟩ := H.off_dvd J.left J.right hn
  rw [difference q J.left J.right]
  exact ⟨F,H.leading_term J hF,H.all_close J.left J.right hn.le J.close,hF⟩

end Frame

end StanleyM3.Three

