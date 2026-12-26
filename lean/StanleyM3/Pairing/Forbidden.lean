module
public import StanleyM3.Pairing.BlockWindow

/-! The top marked row is divisible by z^(m-2q). Replacing the maximum
index by the earlier one forces (1+z)^(q+1) in the neighboring row.
These two coprime factors jointly exceed the available degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

theorem excess_contradiction {P Q : R[X]} (hP : P.natDegree ≤ m-q)
    (hQ : Q.natDegree ≤ m-1-q) (hq : 2*q < m)
    (hd : X^(m-2*q) ∣ P) (he : (1+X)^(q+1) ∣ Q)
    (hs : P + (m:R[X])*Q = (1+X)^(m-q) * C A) : A = 0 := by
  have hc : IsCoprime (X:R[X]) (1+X) := ⟨-1,1,by ring⟩
  have hpow : IsCoprime (X^(m-2*q):R[X]) ((1+X)^(q+1)) := hc.pow
  have hh : (1+X)^(q+1) ∣ P := by
    have hz : (1+X)^(q+1) ∣ P + (m:R[X])*Q := by
      rw [hs]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have := dvd_sub hz (dvd_mul_of_dvd_right he (m:R[X]))
    rwa [add_sub_cancel_right] at this
  have hx : (1+X:R[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (eval (0:R)) h
    simp at h0
  have hz : P = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt (hpow.mul_dvd hd hh)
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hx),natDegree_X_pow,
      natDegree_pow,add_comm (1:R[X]),← C_1,natDegree_X_add_C,mul_one]
    omega
  rw [hz,zero_add] at hs
  by_contra hne
  have hn := natDegree_mul_le (p := (m:R[X])) (q := Q)
  rw [hs,natDegree_mul (pow_ne_zero _ hx) (C_ne_zero.mpr hne),natDegree_C,natDegree_pow,
    add_comm (1:R[X]),← C_1,natDegree_X_add_C,natDegree_natCast] at hn
  omega

namespace Here
variable (w : Here a m s k j b t l h u)
include w

theorem upper_forbidden (hp : 0 < q) (hq : 2*q < m) (hd : d < m-2*q) :
    block a m k j (k-t) 0 l h m q d = 0 := by
  by_contra hn
  have ht := w.small
  have h₀ := w.stageJ.block_interval (by omega) w.positive (by omega) (by omega) hn
  let r := j-k-t
  have hr : j+(k-t) = 2*k+r := by unfold r; omega
  have hrk : q*r < k := by
    have hx := Nat.mul_lt_mul_of_pos_left (show r < j-k by
      unfold r;have := w.tpos; omega) hp
    exact hx.trans_le ((Nat.mul_le_mul_right _ (by omega : q ≤ m-1)).trans w.width)
  have hm := Nat.mul_le_mul_right k (show d+2*q+1 ≤ m by omega)
  rw [Nat.add_mul,Nat.add_mul,one_mul,two_mul,Nat.add_mul] at hm
  rw [hr,Nat.mul_add,two_mul k,Nat.mul_add] at h₀
  omega

theorem lower_forbidden (hp : 0 < q) (hq : 2*q < m) (hd : d ≤ m-1-q)
    (hbig : m-1-q-d ≤ q) :
    block a m k j (k-t) (earlierIndex k s) l h (m-1) q d = 0 := by
  by_contra hn
  have ht := w.small
  have h₀ := (w.stageJ.block_interval (by omega) w.prior.1 (by omega) hd hn).1
  let r := j-k-t
  let c := m-1-q-d
  have hr : j+(k-t) = 2*k+r := by unfold r; omega
  have hrp : 1 ≤ q*r := Nat.mul_pos hp (show 0 < r by unfold r;omega)
  have hi : earlierIndex k s+1+s = k := by unfold earlierIndex;have := w.smaller_lt;omega
  have hc : c*k + earlierIndex k s + 1 ≤ q*k+q*r+c*earlierIndex k s := by
    by_cases hz : c = 0
    · have hk := Nat.mul_le_mul_right k (show 1 ≤ q from hp)
      rw [one_mul] at hk
      rw [hz,zero_mul,zero_mul]
      omega
    have h₁ := Nat.mul_le_mul_right k (show c ≤ q from hbig)
    have h₂ := Nat.mul_le_mul_right (earlierIndex k s) (show 1 ≤ c from Nat.pos_of_ne_zero hz)
    rw [one_mul] at h₂
    omega
  have hm : m*k = c*k+q*k+d*k+k := by
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.succ_mul]
    congr 1
    unfold c; omega
  rw [hr,Nat.mul_add,two_mul k,Nat.mul_add] at h₀
  unfold c at hc hm
  omega

theorem delta_zero (hp : 0 < q) (hq : 2*q < m) :
    deltaAt k l h (scaled (k-t) (upperLayer j t)) q = 0 := by
  have he := w.probe.profile_identity w.prior (show q < m by omega)
  apply (mul_eq_zero.mp (excess_contradiction (profile_degree ..) (profile_degree ..)
    hq _ _ he)).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · unfold profile homPoly
    apply Finset.dvd_sum
    intro d _
    by_cases hd : d < m-2*q
    · rw [w.upper_forbidden hp hq hd,map_zero,mul_zero]
      exact dvd_zero _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (not_lt.mp hd)) _) _
  unfold profile homPoly
  apply Finset.dvd_sum
  intro d hd
  by_cases hb : m-1-q-d ≤ q
  · rw [w.lower_forbidden hp hq (Nat.le_of_lt_succ (Finset.mem_range.mp hd)) hb,
      map_zero,mul_zero]
    exact dvd_zero _
  have hdv : (1+X:R[X]) ∣ -1-C (scalar 1)*X := by
    refine ⟨-1,?_⟩
    rw [scalar,map_one,map_one]
    ring
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_trans (pow_dvd_pow _ (not_le.mp hb)) (pow_dvd_pow_of_dvd hdv _)) _) _

theorem second_lower_zero (hm : m ≤ 4) :
    profile a m k j (k-t) 0 l h 1 (m-1) 2 = 0 := by
  unfold profile homPoly
  apply Finset.sum_eq_zero
  intro d hd
  have ht := w.small
  have hd' := Finset.mem_range.mp hd
  have hz : block a m k j (k-t) 0 l h (m-1) 2 d = 0 := by
    by_contra hn
    have h₀ := (w.stageJ.block_interval (by omega) w.positive
      (by have := w.three; omega) (by omega) hn).1
    have := Nat.mul_le_mul_right k hm
    omega
  rw [hz,map_zero,mul_zero]

end Here
end StanleyM3.Pairing

