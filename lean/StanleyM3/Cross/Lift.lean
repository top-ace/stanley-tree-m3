module
public import StanleyM3.Cross.Interval
public import StanleyM3.Cross.Lead

/-! Lifting from x=−1−z in the same original interval. Below Nk the
unique lift uses xzᴺ. Above Nk the restricted expression lifts as it stands. -/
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

variable {n r : ℕ}

theorem pure_mul (h : Pure n A) (g : Pure r B) : Pure (n+r) (A*B) := by
  rw [Pure,map_mul,h,g,map_mul,pow_add]
  ring

theorem pure_mark (n r : ℕ) : Pure (n*r) (p r ^ n) := by
  rw [Pure,map_pow,wt_p,mul_pow,← pow_mul,mul_comm r,map_pow]

theorem pure_fixed (h : Pure n A) (hr : n < r) : pderiv r A = 0 := by
  apply Connected.pderiv_of_degree
  rw [h]
  exact (natDegree_C_mul_X_pow_le ..).trans_lt hr

theorem band_head (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) :
    Band ((m-1)*a) a (headTerm a k w l h) := by
  refine ⟨(head_low q b hw).mono (by omega),?_⟩
  rw [← Nat.succ_mul,show (m-1).succ = m by have := q.three;omega]
  exact head_high q.toPair _ _

theorem band_low (hm : 0 < m) (hk : m*k < a) (hA : Pure w A) (hw : w ≤ (m-1)*k) :
    Band ((m-1)*a) a (A*p (a-k)^(m-1)*p a) ∧
      Band ((m-1)*a) a (A*p (a-k)^(m-1)*p (a-k)) := by
  have h₀ : k < a := (Nat.le_mul_of_pos_left k hm).trans_lt hk
  have h₁ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel h₀.le]
  have ht := pure_mul hA (pure_mark (m-1) (a-k))
  exact ⟨Band.of_pure (pure_mul ht (wt_p a)) (by omega) (by omega),
    Band.of_pure (pure_mul ht (wt_p (a-k))) (by omega) (by omega)⟩

theorem band_high (hk : k < a) (hA : Pure w A) (hw : (m-1)*k < w) (hw' : w < a) :
    Band ((m-1)*a) a (A*p (a-k)^(m-1)) := by
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel hk.le]
  exact Band.of_pure (pure_mul hA (pure_mark (m-1) (a-k))) (by omega) (by omega)

variable (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
  (b : Book a m s k l h u v (rate a k) w 1 0)
include q p₀ b

theorem lift_low_same (i : Fin m) (ht : tag k (y i) = tag k (x i)) (hw : w ≤ (m-1)*k) :
    headTerm a k w l h =
      -(rowLead k x y i * p (a-k)^(m-1) * p a) -
        rowLead k x y i * p (a-k)^(m-1) * p (a-k) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  obtain ⟨h₁,h₂⟩ := band_low (by have := q.three;omega) q.narrow (lead_pure q p₀ b i) hw
  apply (band_head q b hg).unique (h₁.neg.sub h₂) (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_left ht,map_sub,map_neg,map_mul,map_mul,map_pow,
    HighCol.fixed (pure_fixed (lead_pure q p₀ b i) (hg.trans q.gap_lt)),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega),subst_at,map_mul,map_mul,
    map_pow,HighCol.fixed (pure_fixed (lead_pure q p₀ b i) (hg.trans q.gap_lt)),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega)]
  ring

theorem lift_low_different (i : Fin m) (ht : tag k (y i) ≠ tag k (x i)) (hw : w ≤ (m-1)*k) :
    headTerm a k w l h = -(rowLead k x y i * p (a-k)^(m-1) * p a) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  obtain ⟨h₁,_⟩ := band_low (by have := q.three;omega) q.narrow (lead_pure q p₀ b i) hw
  apply (band_head q b hg).unique h₁.neg (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_right ht,map_neg,map_mul,map_mul,map_pow,
    HighCol.fixed (pure_fixed (lead_pure q p₀ b i) (hg.trans q.gap_lt)),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega),subst_at]
  ring

theorem lift_high_same (i : Fin m) (ht : tag k (y i) = tag k (x i)) (hw : (m-1)*k < w) :
    headTerm a k w l h = rowLead k x y i * p (a-k)^(m-1) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  have ha := hg.trans q.gap_lt
  have h₁ := band_high (by omega) (lead_pure q p₀ b i) hw ha
  apply (band_head q b hg).unique h₁ (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_left ht,map_mul,map_pow,
    HighCol.fixed (pure_fixed (lead_pure q p₀ b i) ha),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega),mul_one]

theorem lift_high_different (i : Fin m) (ht : tag k (y i) ≠ tag k (x i)) (hw : (m-1)*k < w) :
    headTerm a k w l h = rowLead k x y i * p (a-k)^(m-1) +
      rowLead k x y i * p (a-k)^(m-1) * p (a-k) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  have ha := hg.trans q.gap_lt
  have hw' : w < m*k := by
    have h := row_sum q p₀ b i
    rw [q.tag_diff (p₀.mem_left i) (p₀.mem_right i) ht] at h
    have hr := (row_bounds q p₀ i).1
    have hn := Nat.mul_lt_mul_of_pos_left (show k-1 < k by have := q.positive;omega)
      (show 0 < m-1 by have := q.three;omega)
    have hc : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
    omega
  have hl := lead_pure q p₀ b i
  have h₁ := band_high (by omega) hl hw ha
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  have hc : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
  have h₃ := Band.of_pure (a:=a) (n:=(m-1)*a)
    (pure_mul (pure_mul hl (pure_mark (m-1) (a-k))) (wt_p (a-k))) (by omega) (by omega)
  apply (band_head q b hg).unique (h₁.add h₃) (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_right ht,map_add,map_mul,map_pow,
    HighCol.fixed (pure_fixed hl ha),subst_ne _ (show a-k ≠ a by have := q.positive;omega),
    map_mul,map_mul,map_pow,HighCol.fixed (pure_fixed hl ha),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega)]
  ring

end StanleyM3.Cross
