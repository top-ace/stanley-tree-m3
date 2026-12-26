module
public import StanleyM3.Obstruction.Means

/-! Computing the quadratic in the averaged first correction. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open Moments (divided divided_erase)
variable {g : Candidates} {β : ℚ}

theorem divided_square {f : Fin g.m → ℚ} {a b c : ℚ}
    (he : ∀ i, f i = a+b*g.b i + c*(g.b i)^2) (i : Fin g.m) :
    divided g.b f i =
      ((g.n+2 : ℕ) : ℚ) * b + c * (∑ j, g.b j) + ((g.n+1 : ℕ) : ℚ) * c * g.b i := by
  rw [divided_erase]
  have h (j : Fin g.m) (hj : j ∈ g.others i) :
      (f j-f i)/(g.b j - g.b i) = (b+c*g.b i) + c*g.b j := by
    rw [he,he,div_eq_iff (g.other hj)]
    ring
  rw [sum_congr rfl h,sum_add_distrib,sum_const,nsmul_eq_mul,g.card_others,← mul_sum,
    ← add_sum_erase _ g.b (mem_univ i)]
  unfold Candidates.others
  push_cast
  ring

namespace Candidates.Run
variable (u : g.Run g.finalCost)

theorem bar_quad (i : Fin g.m) : u.bar i 2 =
    sc (mean g (pairAt g.k g.k) i) * p g.k ^ 2 +
    sc (mean g (pairAt g.k g.r) i) * (p g.k * p g.r) +
    sc (mean g (pairAt g.r g.r) i) * p g.r ^ 2 := by
  rw [bar,final_quad (g.left_size i),final_quad (g.right_size i)]
  have he (x y : ℚ) : sc ((x+y)/2) = (sc x + sc y) * sc (1/2) := by
    rw [show (x+y)/2 = (x+y)*(1/2) by ring]
    simp only [sc,map_add,map_mul]
  simp only [mean,he,quadraticRow,pairAt]
  ring

theorem avg_quad (i : Fin g.m) : u.avg i 2 =
    sc (divided g.b (mean g (pairAt g.k g.k)) i) * p g.k ^ 2 +
    sc (divided g.b (mean g (pairAt g.k g.r)) i) * (p g.k * p g.r) +
    sc (divided g.b (mean g (pairAt g.r g.r)) i) * p g.r ^ 2 := by
  rw [u.avg_diff,divided_erase,divided_erase,divided_erase]
  simp only [sc,map_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [u.bar_quad,u.bar_quad]
  simp only [div_eq_mul_inv,map_mul,map_sub,sc]
  ring

end Candidates.Run

theorem Aligned.correction (h : Aligned g β) (u : g.Run g.finalCost)
    (i j : Fin g.m) (hji : g.b j ≠ g.b i) :
    ∃ δ lam, sc ((g.b j-g.b i)⁻¹) * (u.avg j 2 - u.avg i 2) = quadratic u.w β δ lam := by
  let L v w := divided g.b (mean g (pairAt v w))
  let D v w := (g.b j-g.b i)⁻¹ * (L v w j - L v w i)
  have hrr : D g.r g.r = ((g.n+1:ℕ):ℚ)/2 * β^2 := by
    obtain ⟨a,b,he⟩ := h.square
    unfold D L
    apply mul_left_cancel₀ (sub_ne_zero.mpr hji)
    rw [divided_square he,divided_square he,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hji)]
    ring
  refine ⟨D g.k g.k,D g.k g.r / β,?_⟩
  have he : quadratic u.w β (D g.k g.k) (D g.k g.r/β) =
      sc (D g.k g.k) * p g.k^2 + sc (D g.k g.r) * (p g.k * p g.r) +
        sc (D g.r g.r) * p g.r^2 := by
    have hb : sc (D g.k g.r/β) * sc β = sc (D g.k g.r) := by
      simp only [sc,← map_mul,div_mul_cancel₀ _ h.ne]
    rw [hrr,← hb]
    change sc (D g.k g.k) * p g.k^2 + sc (D g.k g.r/β) * p g.k * (sc β * p g.r) +
      sc (((g.n+1:ℕ):ℚ)/2) * (sc β * p g.r)^2 = _
    rw [show sc (((g.n+1:ℕ):ℚ)/2 * β^2) =
        sc (((g.n+1:ℕ):ℚ)/2) * (sc β)^2 by simp only [sc,map_mul,map_pow]]
    ring
  rw [he,u.avg_quad,u.avg_quad]
  simp only [D,L,sc,map_mul,map_sub]
  ring

end StanleyM3.Obstruction
