module
public import StanleyM3.Cross.Precision

/-! First completion. Earlier positions are common, hence their derivatives
are multiples of the top derivative. The mixed completion recurrence then
excludes the full intermediate interval through mk+s. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

theorem prepared (q : Mixed a m s c k l h u v) : Prepared a (a-k) l h u v := by
  apply q.prepared q.failure.prefix
  have hh := q.failure.before.marks
  rwa [Nat.sub_add_cancel q.positive] at hh

theorem full_mix (q : Pair a m s l h u v) (he : u = v) (hs : s < a-k) (d n : ℕ) :
    mix a (a-k) d n (delta l h u v) = mix a (a-k) d n (core l h)*forest u := by
  have h₀ (w) (hw : w ∈ u) := ((order_le_total hw).trans_eq q.totL).trans_lt hs
  rw [delta,← he,mix_sub,mix_forest h₀ (Nat.sub_le _ _),mix_forest h₀ (Nat.sub_le _ _),
    core,mix_sub,sub_mul]

theorem complete_weight (hm : 0 < m) (hk : k ≤ a) :
    (m-1)*(a-k)+(a-k)+m*k = m*a := by
  rw [← Nat.succ_mul,show (m-1).succ=m by omega,← Nat.left_distrib,Nat.sub_add_cancel hk]

variable (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
  (b : Book a m s k l h u v (rate a k) w 1 0)
include q b

theorem High.small_total (g : High a m k w l h) (hw : w < gap l h u v) : s < a-k := by
  have hh := g.lower q b hw
  have hm := q.three
  have hk := Nat.le_mul_of_pos_left k (show 0 < m-1 by omega)
  have ha := hw.trans q.gap_lt
  omega

theorem High.full_start (g : High a m k w l h) (hw : w < gap l h u v) :
    Starts w (mix a (a-k) 0 (m-1) (delta l h u v)) := by
  rw [full_mix q.toPair (g.smaller q b hw) (g.small_total q b hw)]
  simpa only [add_zero] using (g.precision_z q b).mul (forest_start u)

theorem High.completed (g : High a m k w l h) (hw : w < gap l h u v) : m*k+s < w := by
  by_contra! hz
  have he := g.smaller q b hw
  have hs := g.small_total q b hw
  have hk := q.positive
  have hh := q.half
  have hc := complete_weight (by have := q.three;omega : 0 < m) (by omega : k ≤ a)
  have h₁ : mix a (a-k) (0+1) (m-1) (delta l h u v) = 0 := by
    rw [full_mix q.toPair he hs,g.top_zero q b hw,zero_mul]
  have hp := (prepared q).mix_prefix q.toPair (by omega) (by omega) (k:=w+1)
    (by rw [zero_mul];omega) h₁ (fun _ => by
      rw [full_mix q.toPair he hs]
      exact (g.precision_x q b (hw.trans q.gap_lt) _).vanish_left _)
  exact (g.full_start q b hw).2 (layers_agree hp (by omega))

include p₀

theorem same_window (ht : Same k x y) : u = v ∧ m*k+s+2 ≤ w := by
  have hw := gap_strict q p₀ b
  have g := high_lift q p₀ b (same_large q p₀ b ht)
  have he := g.smaller q b hw
  have hs := g.small_total q b hw
  refine ⟨he,?_⟩
  have hl := g.completed q b hw
  by_contra! hb
  have hm := q.three
  have hh := q.half
  have hv : pd (a-k) m (delta l h u v) = 0 := by
    change mix a (a-k) 0 m (delta l h u v) = 0
    rw [full_mix q.toPair he hs,no_top q p₀ ht (by omega),zero_mul]
  have hv' := pd_complete (delta l h u v) (show 0 < a-k by omega)
    (show m*(a-k) ≤ m*a+s+1 from (Nat.mul_le_mul_left m (Nat.sub_le _ _)).trans (by omega))
  rw [zero_delta q.toPair,pd_zero_poly,hv,show complete _ 0 = 0 by simp [complete,layer],
    add_zero,show m*a+s+1-m*(a-k) = w by
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left m (by omega : k ≤ a);omega,
    nsmul_eq_mul] at hv'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)) (g.full_start q b hw).2 hv'.symm

theorem different_window (ht : Different k x y) :
    w ≤ (m-1)*k ∧ ∀ i, headTerm a k w l h = -(rowLead k x y i * p (a-k)^(m-1) * p a) := by
  have hw : w ≤ (m-1)*k := by
    by_contra! hh
    have hv := (high_lift q p₀ b hh).completed q b (gap_strict q p₀ b)
    have hm := q.three
    let i : Fin m := ⟨0,by omega⟩
    have h₀ := row_sum q p₀ b i
    rw [q.tag_diff (p₀.mem_left i) (p₀.mem_right i) (ht i)] at h₀
    have h₁ := (row_bounds q p₀ i).1
    have h₂ := Nat.mul_le_mul_left (m-1) (Nat.sub_le k 1)
    have h₃ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    omega
  exact ⟨hw,fun i => lift_low_different q p₀ b i (ht i) hw⟩

theorem same_diagonal (ht : Same k x y) (i : Fin m) :
    k+s+m+1 ≤ rho (x i) (y i) ∧ rho (x i) (y i)+(m-1)*k < a := by
  have hw := (same_window q p₀ b ht).2
  have hm := q.three
  have hk := q.positive
  have h₁ := row_sum q p₀ b i
  obtain ⟨h₂,h₃⟩ := row_bounds q p₀ i
  have h₄ : (m-1)*(k-1)+(m-1) = (m-1)*k := by
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  have h₅ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have := q.gap_lt
  omega

end StanleyM3.Cross
