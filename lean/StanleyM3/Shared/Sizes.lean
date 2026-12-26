module
public import StanleyM3.Shared.Narrow

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

omit [CharZero K] in
theorem First.positive (w : First g φ n) : 0 < n := by
  obtain ⟨b,_,hn⟩ := w.nonzero
  by_contra! h₀
  apply hn
  rw [Data.row,Data.change,Nat.eq_zero_of_le_zero h₀,coeff_sub,bundle_zero,bundle_zero,g.size_eq,sub_self]

theorem poles_arithmetic {t : ℕ} (hp : 0 < j) (h₁ : j < t) (h₂ : t < m)
    (hb : t + (j+1)*(m-(j+1)-1) ≤ m) :
    (j+2=m ∧ t+1=m) ∨ (j=1 ∧ t=2 ∧ m=4) := by
  by_cases h : j+2=m
  · exact .inl ⟨h,by omega⟩
  rw [Nat.succ_mul] at hb
  have hv := Nat.mul_le_mul_left j (show 1 ≤ m-(j+1)-1 by omega)
  rw [mul_one] at hv
  have hj : j=1 := by omega
  rw [hj,one_mul] at hb
  omega

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem cases : (j+2=m ∧ (g.colors φ).card+1=m) ∨
    (j=1 ∧ (g.colors φ).card=2 ∧ m=4) := by
  obtain ⟨b,hb,hn⟩ := w.sharp
  exact poles_arithmetic w.positive w.short_index w.few (w.pole_budget hb hn)

omit [CharZero K] in
theorem width (hr : (g.leading φ n j).coeff (r+1) ≠ 0) : j+r+1 < m := by
  by_contra! h
  have hh := Nat.mul_le_mul_right a h
  apply hr
  apply grid_high φ g
  rw [← add_assoc]
  have := w.toFirst.positive
  omega

omit [CharZero K] w in
theorem bound (hr : (g.leading φ n j).coeff r ≠ 0) (hw : Window g e) :
    (m-1)*a+s < n+(j+r)*a+j*e := lt_of_not_ge (fun h => hr (hw.low φ h))

theorem single_lower (hj : j+2=m) (hw : Window g e) : a+s < n+j*e := by
  obtain ⟨r,hr,hh,_⟩ := w.two
  have := w.width hh
  have ht := bound hr hw
  rw [← hj,show j+2-1=j+1 by omega,show r=0 by omega,add_zero,Nat.succ_mul] at ht
  omega

theorem double_lower (hj : j=1) (hm : m=4) : a-k < n := by
  obtain ⟨r,hr,hh,_⟩ := w.two
  have := w.width hh
  have ht := bound hr g.window
  rw [hj,hm,one_mul] at ht
  have he := Nat.mul_le_mul_right a (show 1+r ≤ 2 by omega)
  norm_num at ht
  have := g.short
  omega

theorem double_pole (hj : j=1) (ht : (g.colors φ).card=2) (hm : m=4)
    {b : K} (hb : b ∈ g.colors φ) : g.pole φ n 2 b ≠ 0 := by
  obtain ⟨y,hy,hn⟩ := w.sharp
  rw [show m-(j+1)=2 by omega] at hn
  have hc := w.forces_support w.vanishing hy hn
  have he := Finset.eq_of_subset_of_card_le (show active (g.colors φ) (g.pole φ n 2) ⊆ g.colors φ from
    Finset.filter_subset ..) (by omega)
  exact (Finset.mem_filter.mp (he.symm ▸ hb : b ∈ active (g.colors φ) (g.pole φ n 2))).2

theorem double_count (hj : j=1) (ht : (g.colors φ).card=2) (hm : m=4)
    {b : K} (hb : b ∈ g.colors φ) : g.count φ b = 2 := by
  have hh (y) (hy : y ∈ g.colors φ) := (g.pole_pos φ (w.double_pole hj ht hm hy)).2
  have hv : ∑ x ∈ (g.colors φ).erase b, 2 ≤ ∑ x ∈ (g.colors φ).erase b, g.count φ x :=
    Finset.sum_le_sum (fun y hy => hh _ (Finset.mem_of_mem_erase hy))
  rw [Finset.sum_const,Finset.card_erase_of_mem hb,ht] at hv
  have := (Finset.sum_erase_add _ (g.count φ) hb).trans (g.count_total φ)
  norm_num at hv
  have := hh _ hb
  omega

end Initial

end StanleyM3.Shared
