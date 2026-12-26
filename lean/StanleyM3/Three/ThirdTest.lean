module
public import StanleyM3.Three.Packet

/-! Completion with two copies of the previous mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_comm)

theorem extra_two (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ t * G) (hi : i ∈ S) (hi' : i ≠ r)
    (hj : j ∈ S) (hj' : j ≠ r) :
    slice w (pderiv j (pderiv i (pd r t F))) = (t.factorial:ℚ[X]) * read2 j i G := by
  rw [pd_comm,pd_comm]
  exact full_extraction hS hr (by rw [← free_pd hj (hS _ hj),← free_pd hi (hS _ hi),
    he,pd_extra hi',pd_extra hj'])

theorem Packet.three (P : Packet n r w t S F G)
    (hz : z ∈ S) (hz' : z ≠ r) (hi : i ∈ S) (hi' : i ≠ r)
    (hn : n = t*r+2*z+i+w) :
    2*read2 i z G + read2 z z G = 0 := by
  have h₁ := P.big
  have h₂ := P.above _ hz
  have h₃ := P.above _ hi
  have hl := low_geom (low_one (low_iter (low_iter P.low P.mem P.big t) hz h₂ 2) hi h₃) P.above
  have he := completion_geo P.zero (by omega : 0 < r) (by omega : 0 < z) (by omega : 0 < i) hn hl
  have hh : slice w (pderiv i (pderiv z (pderiv z (pd r (t-1) F)))) = 0 := by
    rw [pd_comm,pd_comm,pd_comm]
    exact lower_extraction P.above P.mem
      (by rw [← free_pd hi h₃,← free_pd hz h₂,P.extend hz hz',pd_extra hz',pd_extra hi']) P.pos
  simp only [M3.mix,pd_succ,pd_zero,show 2-1=1 by decide,hh,mul_zero,zero_add,
    Nat.cast_ofNat] at he
  rw [extra_two P.above P.mem P.value hz hz' hi hi',
    extra_two P.above P.mem P.value hz hz' hz hz',mul_left_comm,← mul_add] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem Stripped.lower_two (P : Stripped q r z S x w t G N)
    (h₀ : clearMarks (N 0) = 0) (hz : read z (N 0) = 0)
    (hh : read2 z z (N 0) ≠ 0) : 2*a+s < t*r+2*z+w := by
  have hh' : slice w (pderiv z (pderiv z (pd r t (col a l h u v 0)))) ≠ 0 := by
    rw [extra_two (fun _ h => P.above h) P.mem (P.whole 0) P.prev P.ordered.ne'
      P.prev P.ordered.ne',read2_mul,h₀,hz,clear_minor (fun _ h => P.above h)]
    simp only [zero_mul,add_zero,mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hh
  have he : layer (col a l h u v 0) (t*r+(z+(z+w))) ≠ 0 := by
    apply layer_after_pd
    have ht := layer_hit_one (r := z) (t := 1) (F := pd r t (col a l h u v 0)) hh'
    rwa [one_mul] at ht
  have ht := (q.original he).1
  omega

end StanleyM3.Three

