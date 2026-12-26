module
public import StanleyM3.Gamma.Gate

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {μ : ℕ} {t : Fin m}

structure Mismatch (g : Data a m s k l h u) (x y : Fin m → RTree) (q w b j μ e : ℕ)
    (t : Fin m) : Prop extends Gate g x y q w b j where
  delta : Starts μ (slope (a-j) (y t)-slope (a-j) (x t))
  short_change : μ < j-b
  charge : μ+e=q

theorem Gate.mismatch (p : Gate g x y q w b j) (t : Fin m)
    (hne : Path.code (y t) j ≠ Path.code (x t) j) :
    ∃ μ e, Mismatch g x y q w b j μ e t := by
  have hn : ¬ Agree (j-b) (slope (a-j) (y t)-slope (a-j) (x t)) 0 :=
    fun he => hne (p.same_code t (agree_sub.mp he))
  have he := starts (show slope (a-j) (y t)-slope (a-j) (x t) ≠ 0 by
    intro h;apply hn; rw [h];exact Agree.refl _ _)
  have ht := lt_of_not_ge (fun h => hn (he.1.mono h))
  exact ⟨_,q-first (slope (a-j) (y t)-slope (a-j) (x t)),p,he,ht,by have := p.early;omega⟩

namespace Mismatch
variable (H : Mismatch g x y q w b j μ e t)
include H

theorem large : k < e := by
  have := H.start
  have := H.early
  have := H.short_change
  have := H.charge
  omega

theorem affordable : ∀ i, price a j e i ≤ i := by
  intro i
  have := H.charge
  have := H.space
  unfold price
  split_ifs <;> omega

theorem direction (hi : i < j) : Direction a j (price a j e) (Pairing.part (a-i)) :=
  Direction.free (by have := H.half;omega) (Nat.sub_le ..) (by omega)
    (price_mark H.half e hi)

theorem raised : Direction a j (price a j e) (shift e • Pairing.part (a-j)) := by
  have hp := H.positive
  have hv : Low j (shift e) :=
    (Pairing.low_degree (F:=p 1) (by rw [wt_p];exact (natDegree_C_mul_X_pow_le ..).trans hp)).pow _
  apply Direction.atom _ _ (by have := H.half;omega) (Nat.sub_le ..) (by omega) hv
  rw [price_last,CostLow,shift,map_pow,cost_p,price_low H.half _ _ hp,pow_one,mul_pow]
  exact dvd_mul_left _ _

theorem precision : CostLow (price a j e) w (bigDelta l h) := by
  have hs : Stage a m s k (j-1) 0 l h u := g.stage (by have := H.past;omega)
    (by have := H.half;omega) H.prior
  have ha := H.half
  have hk := H.past
  have he := H.large
  have hc := H.charge
  have ht := H.early
  have h₀ : price a j e a = 0 := by simpa using price_mark ha e H.positive
  apply H.improve h₀ t
  · apply H.tail_cost ha
    intro d hd
    rcases hd.eq_or_lt with rfl|hd
    · rw [price_last,show q-e=μ by omega,← agree_sub]
      exact H.delta.1
    rw [H.matched_mark H.prior (by omega) (by omega) (by omega)]
    exact Agree.refl _ _
  intro i
  have hy := g.right _ (H.memR i)
  have hx := g.left _ (H.memL t)
  apply CostLow.of_high (a:=a) (hs.cross (H.memL t) (H.memR i) |>.original hs.price_le) _
    (price_low ha e)
  · intro r hr
    have hh := price_changed hr
    refine ⟨by omega,?_⟩
    by_cases h : r=a-j
    · rw [h,price_last,Nat.sub_eq_zero_of_le he.le];intro _ hh;omega
    by_cases h' : r=a
    · rw [h',map_sub,tail_no_top hy,tail_no_top hx,sub_zero];exact Agree.refl _ _
    have hv := common_agree g.toGamma H.prior (by omega) (H.inL t) (H.inR i)
      (show a-r ≤ j-1 by omega)
    rw [Nat.sub_sub_self hh.2] at hv
    rw [map_sub,slope_tail hy (by omega),slope_tail hx (by omega),agree_sub]
    exact hv.mono (Nat.sub_le ..)
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((Connected.tail_degree _).trans_eq hy) ((Connected.tail_degree _).trans_eq hx))

end Mismatch

end StanleyM3.Gamma
