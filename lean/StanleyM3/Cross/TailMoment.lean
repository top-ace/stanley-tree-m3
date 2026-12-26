module
public import StanleyM3.Cross.WeightTail

@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}
open Pairing (initial initial_layer Fr emb emb_ne emb_injective)
variable {x y W : Fin m → RTree} {b₀ i₀ t₀ : Fin m} {z : RTree}
variable {F G : R}
variable {L t : ℕ}
variable (g : Mixed a m s c k l h u v) (al : Aligned k l h x y)
variable (C₁ : Column a k r H l h) (C₂ : Column a k d J l h)

def centeredTail {S : Type} [CommRing S] (a : RTree → S) (z w : RTree) := a z-a w

def compareRows {S : Type} [CommRing S] (x y : Fin m → RTree) (f : RTree → S) :=
  (∑ i, f (x i)) - ∑ i, f (y i)

def tripleMon {S : Type} [CommRing S] (T U V : RTree → S) (q e t : ℕ) (x : RTree) :=
  T x^q * (V x^e * U x^t)

include g C₁ C₂ in
theorem Mixed.tail_monomial (hz : z∈l+h) {t' : RTree} (ht : t'∈l+h) (q e t : ℕ) :
    wt ((centered z.Q t')^q * ((grad z d t')^e*(grad z r t')^t)) =
      X^(q*k+(e*J+t*H))*tripleMon (centeredTail (primary k) z)
        (centeredTail (secondary r H) z) (centeredTail (secondary d J) z) q e t t' := by
  simp only [map_mul,map_pow,g.restore_base hz ht,C₁.restore hz ht,C₂.restore hz ht,
    mul_pow,← pow_mul,pow_add,tripleMon,centeredTail]
  rw [Nat.mul_comm q,Nat.mul_comm e,Nat.mul_comm t]
  ring

include g al C₁ C₂ in
theorem Mixed.tail_moment (hd : d=r → J=H) (hz : z∈l+h) (hl : q+t+e < m) :
    X^((m-(q+t+e))*k) ∣ compareRows x y (tripleMon (centeredTail (primary k) z)
      (centeredTail (secondary r H) z) (centeredTail (secondary d J) z) q e t) := by
  have he := moments g al C₁ C₂ hd (g.maximal z hz) hl
  have hm : X^((m-(q+t+e))*k+(q*k+(e*J+t*H))) ∣ wt (sumDiff x y fun w =>
      (centered z.Q w)^q * ((grad z d w)^e*(grad z r w)^t)) :=
    X_pow_dvd_iff.mpr fun _ hj => layers_agree he hj
  have hx (i) : x i∈l+h := by simp [al.mem_left i]
  have hy (i) : y i∈l+h := by simp [al.mem_right i]
  simp only [sumDiff,map_sub,map_sum,fun i => g.tail_monomial C₁ C₂ hz (hx i) q e t,
    fun i => g.tail_monomial C₁ C₂ hz (hy i) q e t,← mul_sum,← mul_sub] at hm
  rw [pow_add,mul_comm] at hm
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hm

end StanleyM3.Cross
