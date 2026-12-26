module
public import StanleyM3.Obstruction.LastInput

/-! Antipodal symmetry excludes repeated imaginary coordinates for
even m. These are the packing estimates used at h = 2 and h = 3. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (alpha Quadratic turn slope slope_mul)
variable {g : Candidates} {A β γ : ℚ}
variable {K : Type} [Field K] [CharZero K] {m : ℕ} {b : Fin m → K} {Q : K[X]}

theorem even_injective (h : Quadratic b Q) (hm : Even m) {t : K} (ht : t^2 = Q.coeff 2) :
    Function.Injective (alpha b) := by
  intro i j he
  by_contra hij
  obtain ⟨l,hl⟩ := h.turn_onto ht i (show (-1 : K)^m = 1 by rw [hm.neg_pow,one_pow])
  have hil : i ≠ l := by
    intro hi
    rw [(h.turn_eq_one ht).mpr hi] at hl
    norm_num at hl
  rw [turn,ite_eq_right hil,div_eq_iff (h.den_ne ht hil)] at hl
  have hz : slope b i l = 0 := by linear_combination hl/2
  have hs := h.secant hil
  have hs' := h.secant hij
  rw [hz,zero_mul] at hs
  rw [he,sub_self,mul_zero] at hs'
  have hb : b l = b j := by
    apply mul_left_cancel₀ h.top_ne
    linear_combination hs' - hs
  have hh := slope_mul h.inj hil
  rw [hz,zero_mul,h.inj hb,he] at hh
  exact Moments.alpha_ne h.inj j (by linear_combination -hh/2)

theorem alpha_injective {b : Fin m → ℚ} {Q : ℚ[X]} (h : Quadratic b Q) (hm : Even m) :
    Function.Injective (alpha b) := by
  let φ := algebraMap ℚ (AlgebraicClosure ℚ)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((Q.map φ).coeff 2) zero_lt_two
  intro i j he
  apply even_injective (h.map φ) hm ht
  rw [← Moments.alpha_map,← Moments.alpha_map,he]

theorem Skew.injective (h : Skew g A 0 γ) (hm : 4 ≤ g.m) :
    Function.Injective g.leftLast := by
  obtain ⟨q,hq⟩ := h.polygon
  have he : Even g.m := by
    rcases (Moments.polygon_rat hq).2 with ht|ht|ht
    · omega
    · rw [ht]; exact ⟨2,rfl⟩
    rw [ht]; exact ⟨3,rfl⟩
  intro i j hij
  rw [(h.form i).1,(h.form j).1,zero_mul,zero_mul,add_zero,add_right_inj] at hij
  exact alpha_injective hq he (mul_left_cancel₀ h.nonzero hij)

theorem Skew.three_r (h : Skew g A 0 γ) (hm : 4 ≤ g.m) : 3*g.r < g.a := by
  obtain ⟨i,hi⟩ := HighCol.rank_member (by omega) (h.injective hm)
  exact (Nat.mul_le_mul_right g.r (show 3 ≤ Path.number (g.x i) g.r by omega)).trans_lt
    ((Path.packing (g.x i) g.r).trans_eq (g.left_size i))

theorem original_zero (w : Window) (m j : ℕ) (hj : j ≤ m) :
    original w 0 m j = (m-j)*w.k + j*w.r := by
  rw [original_tag _ _ hj,tag,zero_add,map_add,orig_single,orig_single,Nat.mul_comm w.k,
    Nat.mul_comm w.r]

namespace Candidates.Run
variable (u : g.Run g.lastCost)

theorem heavy (j : ℕ) : u.w.k*(u.w.n+2) < original u.w 0 g.m j := by
  change g.k*(g.n+2) < orig 0 + g.k*g.m + (g.r-g.k)*j
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show g.n+2 < g.m by have := g.n_add; omega) g.nk) (by omega)

theorem bound_two : original u.w 0 g.m 2 < 2*u.w.a := by
  rw [original_zero _ _ _ (by have := g.three; omega)]
  change (g.m-2)*g.k + 2*g.r < 2*g.a
  have := (Nat.mul_le_mul_right g.k (show g.m-2 ≤ g.m-1 by omega)).trans_lt g.bound_k
  have := g.half
  omega

theorem bound_three (h : Skew g A 0 γ) :
    original u.w 0 g.m 3 < 2*u.w.a ∧
    (u.w.n = 1 → original u.w 0 g.m 3 ≤ u.w.a + u.w.k) := by
  rw [original_zero _ _ _ g.three]
  change (g.m-3)*g.k + 3*g.r < 2*g.a ∧ (g.m-3 = 1 → (g.m-3)*g.k + 3*g.r ≤ g.a+g.k)
  rcases g.three.eq_or_lt with hm|hm
  · rw [← hm,show 3-3=0 by decide,zero_mul]
    have := g.half
    omega
  have := h.three_r hm
  have := (Nat.mul_le_mul_right g.k (show g.m-3 ≤ g.m-1 by omega)).trans_lt g.bound_k
  exact ⟨by omega,fun he => by rw [he,one_mul]; omega⟩

end Candidates.Run
end StanleyM3.Obstruction
