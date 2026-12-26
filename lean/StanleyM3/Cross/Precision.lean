module
public import StanleyM3.Cross.High

/-! Differentiating in either free coordinate preserves the precision of
the leading coefficient. The auxiliary costs on index 0 disappear on cut rows. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

open HFT (cut)
open Pairing (CostLow)

theorem zero_cost_pd {d : ℕ → ℕ} (hd : d r = 0) (hn : CostLow d n F) (j : ℕ) :
    CostLow d n (pd r j F) := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    have he := ih.pd r
    rwa [pd_succ,← show n-d r=n by omega]

theorem next_cost {d : ℕ → ℕ} (hn : CostLow d n F) (he : part d n F = 0) :
    CostLow d (n+1) F := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hh
  · exact he
  exact X_pow_dvd_iff.mp hn i hh

theorem cut_pd (h : cut a F = F) (hp : 0 < r) (hr : r ≤ a) (n : ℕ) :
    cut a (pd r n F) = pd r n F := by
  induction n with
  | zero => exact h
  | succ n ih => rw [pd_succ,← deriv_cut _ hp hr,ih]

theorem cut_core (q : Pair a m s l h u v) : cut a (core l h) = core l h := by
  rw [core,map_sub,forest_cut (fun x hx => (q.left _ hx).le),
    forest_cut (fun x hx => (q.right _ hx).le)]

theorem price_original (hf : cut a F = F) (hn : CostLow (rate a k) n F) : Agree n F 0 := by
  have hh : CostLow (price a k 0) n F := by
    rw [CostLow,← rate_price hf]
    exact hn
  exact hh.original (price_le (Nat.zero_le _))

theorem part_detect {d : ℕ → ℕ} (he : layer (part d w F) i ≠ 0) : layer F i ≠ 0 := by
  intro hz
  apply he
  rw [part,(cost_graded d).comm,hz,map_zero,coeff_zero]

variable (q : Mixed a m s c k l h u v) (b : Book a m s k l h u v (rate a k) w 1 0)
include q b

theorem precision (i j : ℕ) : Agree w (mix a (a-k) i j (core l h)) 0 := by
  have hp : 0 < a-k := by have := q.half;omega
  exact price_original (cut_pd (cut_pd (cut_core q.toPair) q.pos le_rfl i) hp (Nat.sub_le _ _) j)
    (zero_cost_pd b.free.z (zero_cost_pd b.free.x b.big i) j)

theorem more (i : ℕ) (j : ℕ) (he : mix a (a-k) i j (headTerm a k w l h) = 0) :
    Agree (w+1) (mix a (a-k) i j (core l h)) 0 := by
  have hp : 0 < a-k := by have := q.half;omega
  rw [mix,headTerm,pd_part b.free.x,pd_part b.free.z] at he
  exact price_original (cut_pd (cut_pd (cut_core q.toPair) q.pos le_rfl i) hp (Nat.sub_le _ _) j)
    (next_cost (zero_cost_pd b.free.z (zero_cost_pd b.free.x b.big i) j) he)

theorem High.precision_x (g : High a m k w l h) (hw : w < a) (j : ℕ) :
    Agree (w+1) (mix a (a-k) 1 j (core l h)) 0 := by
  apply more q b
  change pd (a-k) j (pderiv a (headTerm a k w l h)) = 0
  rw [g.partial hw q.positive,pd_zero_poly]

theorem High.precision_z (g : High a m k w l h) :
    Starts w (mix a (a-k) 0 (m-1) (core l h)) := by
  have hh := g.detect (by have := q.three;omega) (by have := q.half;omega)
  rw [headTerm,pd_part b.free.z] at hh
  exact ⟨precision q b _ _,part_detect hh⟩

theorem High.top_zero (g : High a m k w l h) (hw : w < gap l h u v) :
    mix a (a-k) 1 (m-1) (core l h) = 0 := by
  have hv := g.precision_x q b (hw.trans q.gap_lt) (m-1)
  apply hv.eq_of_bound _ (by simp)
  have hr : a < 2*(a-k) := by have := q.half;omega
  have hm : 1+(m-1) = m := by have := q.three;omega
  rw [core,mix_sub,mix_top q.left hr (hm.trans q.lenL.symm),mix_top q.right hr (hm.trans q.lenR.symm),
    map_sub,map_nsmul,map_nsmul]
  have ht (t : Multiset RTree) (h₀ : ∀ z ∈ t, z.order = a) :
      (wt (sel (slope (a-k)) t (m-1))).natDegree ≤ (m-1)*k :=
    sel_bound (fun x hx => (slope_bound (h₀ x hx) _).trans (by have := q.half;omega)) _
  have hl := g.lower q b hw
  apply (natDegree_sub_le ..).trans_lt
  apply max_lt_iff.mpr
  exact ⟨(natDegree_smul_le ..).trans_lt ((ht l q.left).trans_lt (by omega)),
    (natDegree_smul_le ..).trans_lt ((ht h q.right).trans_lt (by omega))⟩

end StanleyM3.Cross
