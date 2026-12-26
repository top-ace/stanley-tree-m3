module
public import StanleyM3.Three.ColumnWindow

/-! Placement of the lowest new-mark power with respect to the root
variable and to the previous current mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv)
variable {δ : ℚ[X]}

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem zero_equation : clearMarks (N 0) - clearMarks (N 1) + clearMarks (N 2) = clearMarks G := by
  have he := congrArg clearMarks P.equation
  rw [map_add,map_add,map_mul,map_mul,map_pow,clear_root (fun _ h => P.above h)] at he
  linear_combination he

theorem zeroth (hz : clearMarks G = 0) (i : ℕ) : clearMarks (N i) = 0 := by
  have hh := P.zero_equation.trans hz
  by_contra hi
  have he (j) (h : j ≠ i) : clearMarks (N j) = 0 :=
    not_not.mp (fun hn => h (P.base_only hn hi))
  have hb : i ≤ 2 := by
    by_contra! h
    exact hi (by rw [P.weight (by have := P.power;omega),map_zero])
  interval_cases i
  · rw [he 1 (by decide),he 2 (by decide),sub_zero,add_zero] at hh
    exact hi hh
  · rw [he 0 (by decide),he 2 (by decide),zero_sub,add_zero,neg_eq_zero] at hh
    exact hi hh
  rw [he 0 (by decide),he 1 (by decide),sub_self,zero_add] at hh
  exact hi hh

theorem charged (hi : i ∈ S) : 1 ≤ charge r z i := by
  rw [charge,ite_eq_right (not_lt.mpr (P.bounded _ hi).1)]
  split <;> decide

theorem vanishing₂ (hi : i ∈ S) : pderiv i (N 2) = 0 :=
  thin_limit (P.bound 2) (by have := P.power;have := P.charged hi;omega)

theorem one_equation (hi : i ∈ S) (hz : clearMarks G = 0) :
    read i (N 0) - read i (N 1) = read i G := by
  have h₂ : read i (N 2) = 0 := by rw [read,P.vanishing₂ hi,map_zero]
  rw [← P.equation,read_add,read_add,read_mul,read_mul,P.zeroth hz 1,P.zeroth hz 2,
    h₂,clear_root (fun _ h => P.above h)]
  ring

theorem two_equation (hi : i ∈ S) (hz : clearMarks G = 0)
    (hr : read z (root S x) = -1) :
    read2 z i (N 0) + read i (N 1)*(-1) +
      read z (N 1) * read i (root S x) = read2 z i G := by
  have h₂ : read i (N 2) = 0 := by rw [read,P.vanishing₂ hi,map_zero]
  have h₂' : read z (N 2) = 0 := by rw [read,P.vanishing₂ P.prev,map_zero]
  have hh : read2 z i (N 2) = 0 := by rw [read2,read,P.vanishing₂ hi,map_zero,map_zero]
  have h₁ : read2 z i (N 1) = 0 := read2_thin (P.bound 1)
    (by rw [P.top_price];have := P.power;have := P.charged hi;omega)
  rw [← P.equation,read2_add,read2_add,read2_mul,read2_mul,P.zeroth hz 1,P.zeroth hz 2,
    h₁,hh,h₂,h₂',hr]
  ring


theorem single_split (hi : i ∈ S) (hi' : i ≠ r) (hz : clearMarks G = 0) :
    read i (N 0) = 0 ∨ read i (N 1) = 0 := by
  by_cases h : read i (N 0) = 0
  · exact .inl h
  exact .inr (not_not.mp (fun hh => (by decide : (0:ℕ) ≠ 1)
    (q.unique_column (P.hit hi hi' (P.zeroth hz 0) h) (P.hit hi hi' (P.zeroth hz 1) hh))))

theorem two_places (hz : clearMarks G = 0) (hr : read z (root S x) = -1)
    (hd : read z G = δ) (hh : read2 z z G = 0) :
    (read z (N 0) = δ ∧ read z (N 1) = 0 ∧ read2 z z (N 0) = 0) ∨
    (read z (N 0) = 0 ∧ read z (N 1) = -δ ∧ read2 z z (N 0) = -2*δ) := by
  have h₁ := (P.one_equation P.prev hz).trans hd
  have h₂ := (P.two_equation P.prev hz hr).trans hh
  rw [hr] at h₂
  rcases P.single_split P.prev P.ordered.ne' hz with h|h
  · right
    rw [h] at h₁
    exact ⟨h,by linear_combination -h₁,by linear_combination h₂ - 2*h₁⟩
  left
  rw [h] at h₁ h₂
  exact ⟨by simpa using h₁,h,by simpa using h₂⟩

theorem cubic_next (ht : t = 3) (i : ℕ) :
    read i (N 0) - read i (N 1) + clearMarks (N 1)*read i (root S x) = read i G := by
  have he := P.equation
  rw [P.weight (show 2*(3-2)<t by omega),zero_mul,add_zero] at he
  rw [← he,read_add,read_mul,clear_root (fun _ h => P.above h)]
  ring

theorem three_places (ht : t = 3) (hr : read z (root S x) = -1)
    (hd : clearMarks G = δ) (hh : read z G = 0) :
    (clearMarks (N 0) = δ ∧ clearMarks (N 1) = 0 ∧ read z (N 0) = 0) ∨
    (clearMarks (N 0) = 0 ∧ clearMarks (N 1) = -δ ∧ read z (N 0) = -δ) := by
  have h₀ := P.zero_equation.trans hd
  rw [P.weight (show 2*(3-2)<t by omega),map_zero,add_zero] at h₀
  have h₁ := (P.cubic_next ht z).trans hh
  rw [hr,read_thin (P.bound 1) (by rw [P.top_price,ht];decide)] at h₁
  by_cases he : clearMarks (N 1) = 0
  · rw [he,sub_zero] at h₀
    rw [he] at h₁
    exact .inl ⟨h₀,he,by simpa using h₁⟩
  have ha : clearMarks (N 0) = 0 :=
    not_not.mp fun e => (by decide : (0:ℕ) ≠ 1) (P.base_only e he)
  rw [ha] at h₀
  exact .inr ⟨ha,by linear_combination -h₀,by linear_combination h₁ - h₀⟩

end Stripped
end StanleyM3.Three

