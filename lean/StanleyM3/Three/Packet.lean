module
public import StanleyM3.Three.Restore

/-! Completion identities for the lowest new-mark power. A further
mark of the same size is allowed in the two-mark identity. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_comm)

structure Packet (n r w t : ℕ) (S : Finset ℕ) (F G : R) : Prop where
  zero : complete n F = 0
  above : ∀ i ∈ S, 1 < i
  mem : r ∈ S
  pos : 0 < t
  low : X^w ∣ free S F
  value : (free S F).coeff w = p r^t * G

theorem Stripped.packet (P : Stripped q r z S x w t G N) (ha : a ∈ S) :
    Packet (3*a+s+1) r w t S (delta l h u v) (restored a S u N) :=
  ⟨zero_delta q.toPair,fun _ h => P.above h,P.mem,by have := P.power;omega,
    P.full_low,P.full_factor ha⟩

theorem low_iter (hh : X^w ∣ free S F) (hi : i ∈ S) (hs : 1 < i) (n : ℕ) :
    X^w ∣ free S (pd i n F) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [← free_pd_iter hi hs,X_pow_dvd_iff.mp hh j hj,pd_zero_poly]

theorem low_one (hh : X^w ∣ free S F) (hi : i ∈ S) (hs : 1 < i) :
    X^w ∣ free S (pderiv i F) := low_iter hh hi hs 1

theorem low_geom (hh : X^w ∣ free S F) (hs : ∀ i ∈ S, 1 < i) :
    X^w ∣ geom F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [← clear_coeff hs,X_pow_dvd_iff.mp hh j hj,map_zero]

namespace Packet
variable (P : Packet n r w t S F G)
include P

theorem big : 1 < r := P.above _ P.mem

theorem extend (hi : i ∈ S) (he : i ≠ r) :
    (free S (pderiv i F)).coeff w = p r^t * pderiv i G := by
  rw [← free_pd hi (P.above _ hi),P.value,pd_extra he]

theorem lower (hi : i ∈ S) (he : i ≠ r) :
    slice w (pderiv i (pd r (t-1) F)) = 0 := by
  rw [pd_comm]
  exact lower_extraction P.above P.mem (P.extend hi he) P.pos

theorem lower_two (hi : i ∈ S) (hi' : i ≠ r) (hj : j ∈ S) (hj' : j ≠ r) :
    slice w (pderiv j (pderiv i (pd r (t-1) F))) = 0 := by
  rw [pd_comm,pd_comm]
  exact lower_extraction P.above P.mem
    (by rw [← free_pd hj (P.above _ hj),P.extend hi hi',pd_extra hj']) P.pos

theorem more (hi : i ∈ S) :
    slice w (pderiv i (pd r t F)) =
      (if i = r then ((t+1).factorial:ℚ[X]) else (t.factorial:ℚ[X])) * read i G := by
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl,← pd_succ,slice,← clear_coeff P.above,
      ← free_pd_iter P.mem P.big,P.value,clear_next P.big];rfl
  rw [ite_eq_right h]
  exact marked_extraction P.above P.mem P.value hi h

theorem one (hi : i ∈ S) (hi' : i ≠ r) (hn : n=t*r+i+w) : clearMarks G = 0 := by
  have h₁ := P.big
  have h₂ := P.above _ hi
  have hh := mixed_completion P.zero (by omega : 0 < r) (by omega : 0 < i) hn
  have hl := low_geom (low_one (low_iter P.low P.mem P.big t) hi h₂) P.above
  have he := congrArg (fun H => (geom H).coeff w) hh
  rw [map_add,map_nsmul,map_add,early_complete hl,add_zero,geom_layer,geom_layer,coeff_add,
    nsmul_eq_mul,coeff_natCast_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,
    ite_eq_left rfl,map_zero geom,coeff_zero] at he
  change (t:ℚ[X])*slice w (pderiv i (pd r (t-1) F)) + slice w (pd r t F) = 0 at he
  rw [P.lower hi hi',mul_zero,zero_add,full_extraction P.above P.mem P.value] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem two (hi : i ∈ S) (hi' : i ≠ r) (hj : j ∈ S) (hn : n = t*r+i+j+w) :
    read i G + read j G = 0 := by
  have h₁ := P.big
  have h₂ := P.above _ hi
  have h₃ := P.above _ hj
  have hl := low_geom (low_one (low_one (low_iter P.low P.mem P.big t) hi h₂) hj h₃) P.above
  have he := completion_two P.zero (by omega : 0 < r) (by omega : 0 < i) (by omega : 0 < j) hn hl
  by_cases hh : j = r
  · subst j
    rw [pderiv_comm r i,← pd_succ,Nat.sub_add_cancel P.pos,P.more hi,P.more P.mem,
      ite_eq_left rfl,ite_eq_right hi',Nat.factorial_succ t,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t+1)) :
      ((t+1).factorial:ℚ[X]) ≠ 0)
    rw [Nat.factorial_succ t,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_zero]
    linear_combination he
  rw [P.lower_two hi hi' hj hh,mul_zero,zero_add,P.more hi,P.more hj,
    ite_eq_right hi',ite_eq_right hh,← mul_add,add_comm (read j G)] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end Packet
end StanleyM3.Three

