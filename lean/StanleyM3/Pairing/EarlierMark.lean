module
public import StanleyM3.Pairing.Entries

/-! Complete one mark of size a-i and m-1 marks of size a-k.
The factorials for ordered derivatives are retained on both entries.
In particular the repeated size is supplied by completion only once. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv)

def earlierIndex (k s : ℕ) := k-s-1

theorem layer_left (h : Agree n F 0) (A : R) :
    layer (F*A) n = layer F n * layer A 0 :=
  leading_product h (show Agree 0 A 0 from fun _ hi => by omega)

theorem layer_right (h : Agree n F 0) (A : R) :
    layer (A*F) n = layer A 0 * layer F n := by
  rw [mul_comm,layer_left h,mul_comm]

theorem complete_zero (h : Agree n F 0) : complete n F = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [layers_agree h (Finset.mem_range.mp hi),mul_zero]

theorem Gamma.mixed_low (g : Gamma a m s k l h u) (j t : ℕ) :
    Agree (m*k) (mix a (a-k) j t (bigDelta l h)) 0 := by
  have hh := (g.basic.free (j := k) le_rfl (.inr rfl)).cost_pow
    (g.basic.top.cost_pow g.basic.precision j) t
  rw [part_pow,part_pow] at hh
  exact hh.original g.basic.price_le

theorem Gamma.mark_before (g : Gamma a m s k l h u) (hi : i < k)
    (hx : x ∈ l+h) (t : ℕ) :
    mix (a-i) (a-k) 1 t (bigDelta l h) =
      slope (a-i) x * mix a (a-k) 1 t (bigDelta l h) := by
  have hc (y) (hy : y ∈ l+h) : pderiv (a-i) y.Q = slope (a-i) x :=
    g.failure.before.marks i (by omega) y hy x hx
  have he : pderiv (a-i) (bigDelta l h) = slope (a-i) x * pderiv a (bigDelta l h) := by
    rw [bigDelta,map_sub,map_sub,
      common_deriv g.left (fun z hz => hc z (Multiset.mem_add.mpr (.inl hz))),
      common_deriv g.right (fun z hz => hc z (Multiset.mem_add.mpr (.inr hz))),mul_sub]
  have hz : pderiv (a-k) (slope (a-i) x) = 0 :=
    Connected.pderiv_of_degree ((slope_bound (g.maximal x hx) _).trans_lt
      (by have := g.short; omega))
  rw [mix,mix,pd_succ,pd_zero,he,pd_const_mul hz,pd_succ,pd_zero]

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem mark_clear : ∀ z ∈ u, z.order < a-k := by
  intro z hz
  have ho := order_le_total hz
  rw [w.totL] at ho
  have := w.smaller_lt
  have := w.short
  omega

theorem low_forest (hi : i < k) (j t : ℕ) :
    mix (a-i) (a-k) j t (delta l h u u) =
    mix (a-i) (a-k) j t (bigDelta l h) * forest u := by
  rw [delta,mix_sub,mix_forest w.mark_clear (by omega),mix_forest w.mark_clear (by omega),
    bigDelta,mix_sub,sub_mul]

theorem earlier_sum (hx : x ∈ l+h) (hi : i = earlierIndex k s) :
    pairCoeff a m k l h 0 + scalar (bit x i) * pairCoeff a m k l h 1 = 0 := by
  have hs := w.smaller_lt
  have hm := w.three
  have hk := w.short
  unfold earlierIndex at hi
  have hil : i < k := by omega
  have hn : m*a+s+1 = 1*(a-i)+(m-1)*(a-k)+m*k := by
    have ht (b : ℕ) : m*b = (m-1)*b+b := by
      rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    have := Nat.mul_le_mul_left (m-1) (show k ≤ a by omega)
    rw [ht a,ht k,one_mul,Nat.mul_sub]
    omega
  have he := mix_complete (delta l h u u) (show 0 < a-i by omega)
    (show 0 < a-k by omega) hn
  have hzero (t : ℕ) : mix (a-i) (a-k) 0 t (bigDelta l h) =
      mix a (a-k) 0 t (bigDelta l h) := by rw [mix,mix,pd_zero,pd_zero]
  have hf (t : ℕ) : Agree (m*k)
      (slope (a-i) x * mix a (a-k) 1 t (bigDelta l h)) 0 := by
    simpa using (Agree.refl (m*k) (slope (a-i) x)).mul (w.mixed_low 1 t)
  have hz := (hf (m-1)).vanish_right (forest u)
  rw [mul_comm (forest u)] at hz
  rw [zero_delta w.toPair,show mix (a-i) (a-k) 1 (m-1) 0 = 0 by simp [mix],
    Nat.sub_self,one_smul,w.low_forest hil,w.low_forest hil,w.low_forest hil,
    hzero,w.mark_before hil hx,w.mark_before hil hx,complete_zero hz,add_zero,
    layer_left (w.mixed_low 0 _),layer_left (hf _),(forest_bound u).2,mul_one,mul_one,
    layer_right (w.mixed_low 1 _),slope_at_zero (w.maximal x hx) (by omega),
    ← mul_smul_comm,eq_comm] at he
  rw [pair_zero,pair_one]
  simpa only [mix,pd_zero,pd_succ,pd_comm] using he

theorem earlier_present (hx : x ∈ l+h) : Present x (earlierIndex k s) := by
  by_contra hn
  have hh := w.earlier_sum hx rfl
  rw [bit,ite_eq_right hn,scalar,map_zero,zero_mul,add_zero] at hh
  exact w.pure_nonzero hh

theorem three_of_missing (hx : x ∈ l+h) (hn : ¬ Present x k) : m = 3 := by
  have hh := w.earlier_sum hx rfl
  obtain ⟨h₀,h₁⟩ := w.absent_entries hx hn
  rw [bit,ite_eq_left (w.earlier_present hx),scalar,map_one,one_mul,h₀,h₁,
    ← sub_eq_add_neg,sub_eq_zero] at hh
  have he : m = m.choose 2 := by exact_mod_cast mul_right_cancel₀ w.signed_ne hh
  have hc := Nat.choose_succ_right_eq m 1
  rw [show m.choose 1 = m by simp,show 1+1 = 2 by rfl,← he] at hc
  have hm := w.three
  have := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) hc
  omega

end Unmatched

theorem earlier (w : Unmatched a m s k l h u) :
    s < k ∧ (∀ x ∈ l+h, Present x (earlierIndex k s)) ∧
      (m ≠ 3 → ∀ x ∈ l+h, Present x k) :=
  ⟨w.smaller_lt,fun _ hx => w.earlier_present hx,
    fun hm _ hx => by_contra fun hn => hm (w.three_of_missing hx hn)⟩
end StanleyM3.Pairing

