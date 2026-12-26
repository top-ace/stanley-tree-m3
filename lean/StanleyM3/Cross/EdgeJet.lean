module
public import StanleyM3.Cross.Calibration

/-! At a fixed root the diagonal is inert and every other factor
has the common first ratio. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)

open Pairing (CostLow)

def fixedR (a k H : ℕ) (x : Fin m → RTree) (b t : Fin m) := layer (L a k x b t) H
def fixedS (a j H g : ℕ) (x : Fin m → RTree) (b t : Fin m) := layer (V a j x b t) (H-g)
def gapQ (x y : Fin m → RTree) (b i : Fin m) := tailQ (y i)-tailQ (x b)

theorem zero_at {F : R[X]} (h : X^(n+1) ∣ F) : At F n 0 :=
  ⟨(pow_dvd_pow X (Nat.le_succ _)).trans h, X_pow_dvd_iff.mp h _ (Nat.lt_succ_self _)⟩

theorem shift_at (hh : Agree n F 0) (j : ℕ) : At (X^j * wt F) (j+n) (layer F n) := by
  have he : At (X^j) j (1:R) := ⟨dvd_refl _,by rw [coeff_X_pow,ite_eq_left rfl]⟩
  simpa only [one_mul] using he.mul
    (show At (wt F) n (layer F n) from ⟨by simpa only [sub_zero] using agree_iff.mp hh,rfl⟩)

include q

theorem Edge.fixedR_ne (ht : t ≠ b) : fixedR a k H x b t ≠ 0 := (q.top_start ht).2

theorem Edge.fixedS_ne (ht : t ≠ b) : fixedS a j H g x b t ≠ 0 := (q.next_start ht).2

theorem Edge.gap_jet (b i : Fin m) :
    jet1 a k g (a-j) (gapQ x y b i) = X^g * wt (V' a j x y b i) ∧
      jet2 a k g (a-j) (gapQ x y b i) = 0 := by
  have hk := q.half_j
  have hp := q.later
  have hc := q.move.low
  have he : pderiv (a-j) (gapQ x y b i) = V' a j x y b i := by
    rw [gapQ,map_sub,slope_tail (q.right_order i) (by omega),slope_tail (q.left_order b) (by omega)]
    rfl
  obtain ⟨h₁,h₂⟩ := fixed_slope (q.left_order b) hc
  obtain ⟨h₃,h₄⟩ := fixed_slope (q.right_order i) hc
  constructor
  · rw [jet1,he,paid,series,freePrice,price_inactive
      (show pderiv a (V' a j x y b i)=0 by rw [V',map_sub,h₁,h₃,sub_zero])
      (show pderiv (a-k) (V' a j x y b i)=0 by rw [V',map_sub,h₂,h₄,sub_zero])]
  rw [jet2,he,V',map_sub,slope_const (q.right_order i) (by omega),
    slope_const (q.left_order b) (by omega),sub_self]
  simp [paid,series]

theorem Edge.gap_base (hi : i ≠ b) :
    At (series a k (gapQ x y b i)) H (p (a-k)*fixedR a k H x b i) := by
  have hd := q.free_factor b i
  rw [q.node_rank,ite_eq_right hi,q.common_height hi.symm] at hd
  refine ⟨hd,?_⟩
  rw [series,freePrice,gapQ,← rate_price (show HFT.cut a (tailQ (y i)-tailQ (x b)) =
    tailQ (y i)-tailQ (x b) by rw [map_sub,cut_tail (q.right_order i),cut_tail (q.left_order b)]),
    map_sub]
  change (line a k (y i)-line a k (x b)).coeff H=_
  rw [q.coeff_low (q.left_mem b) (q.right_mem i) q.hlt,
    ← q.slope_layer (q.left_mem b) (q.right_mem i) q.hlt,q.paired_slope]
  rfl

theorem Edge.factor_response (ht : t ≠ b) (i : Fin m) :
    RatioJet a k g (a-j) (p (a-k)*fixedR a k H x b t) (fixedS a j H g x b t)
      (gapQ x y b i) (rank k (x b) (y i)) (if i=b then 0 else 1) := by
  have hg := q.advance
  have hh := q.reduce
  have he := q.gap_jet b i
  have hd := q.free_factor b i
  rw [q.node_rank] at hd ⊢
  by_cases hi : i=b
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_left rfl] at hd
    refine ⟨_,0,0,⟨hd,rfl⟩,?_,by rw [he.2];exact ⟨dvd_zero _,coeff_zero _⟩,by simp,by simp⟩
    rw [he.1]
    have h₀ := (shift_at (agree_sub.mpr (q.move.pairs b).symm) g).dvd
    exact zero_at ((pow_dvd_pow _ (by omega)).trans h₀)
  rw [ite_eq_right hi,ite_eq_right hi,q.common_height (Ne.symm hi)]
  refine ⟨_,layer (V' a j x y b i) (H-g),0,q.gap_base hi,?_,
    by rw [he.2];exact ⟨dvd_zero _,coeff_zero _⟩,?_,by simp⟩
  · rw [he.1]
    have hl := shift_at (q.V_traces i b).2.2 g
    rwa [Nat.add_sub_cancel' hh.le] at hl
  rw [Nat.cast_one,one_mul,fixedS,fixedR,fixedR,mul_assoc,q.cross_value ht]
  ring

end StanleyM3.Cross
