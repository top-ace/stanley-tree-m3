module
public import StanleyM3.Cross.Carry

/-! Recover a free-cost prefix from one genuine root. The weight band
may depend on the cost layer. This is useful after subtracting a
direction with coefficients of positive order. -/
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

open Pairing (CostLow)
variable {p' : ℕ} {D : ℕ → ℕ}

theorem eval_current {Y : R[X][X]} {u v : R[X]}
    (hd : ∀ j,X^n ∣ (Y.coeff j)) (hu : u.coeff 0=v.coeff 0) :
    (Y.eval u).coeff n = (Y.eval v).coeff n := by
  obtain ⟨F,hF⟩ := (C_dvd_iff_dvd_coeff ..).mpr hd
  rw [hF,eval_mul,eval_C,eval_mul,eval_C,coeff_X_pow_mul',
    coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self]
  exact HighCol.eval_same_zero _ hu

theorem eval_prefix (hd : D a=0) (hv : cost D B = C B)
    (ha : (cost D A).coeff 0 = B) (hh : CostLow D n F) :
    part D n (subst a A F) = subst a B (part D n F) := by
  rw [← part_evaluation hd hv,part,← cost_at_mark (cost D) a]
  apply eval_current
  · intro i
    rw [coeff_map]
    exact (cost_fit hd F).mp hh _
  rw [ha,coeff_C_zero]

def freePrice (a k : ℕ) := price a k 0

theorem price_a (a k : ℕ) : freePrice a k a = 0 := price_top ..

theorem Opening.price_z (g : Opening a m s c k w H l h u v x y) :
    freePrice a k (a-k)=0 := price_last g.pos g.positive _

theorem Opening.price_Q (g : Opening a m s c k w H l h u v x y) (b : Fin m) :
    (cost (freePrice a k) (-tailQ (x b))).coeff 0 = -(1+p (a-k)) := by
  rw [map_neg,coeff_neg,freePrice,← rate_price (cut_tail (g.left_order b))]
  simp only [show (cost (rate a k) (tailQ (x b))).coeff 0 = origin a k 1 from
    g.account'.large _ (g.left_mem b),origin,Nat.cast_one,one_mul]

theorem Opening.recover (g : Opening a m s c k w H l h u v x y) (b : Fin m)
    (hh : CostLow (freePrice a k) n (subst a (-tailQ (x b)) F))
    (hB : ∀ j<n,∃ d, Band d a (part (freePrice a k) j F)) :
    CostLow (freePrice a k) n F := by
  have hv : cost (freePrice a k) (-(1+p (a-k))) = C (-(1+p (a-k))) := by
    rw [map_neg,map_add,map_one,cost_p,g.price_z,pow_zero,mul_one,map_neg,map_add,map_one]
  apply X_pow_dvd_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have h₀ : CostLow (freePrice a k) j F := X_pow_dvd_iff.mpr fun i hi => ih i hi (hi.trans hj)
    obtain ⟨d,hd⟩ := hB j hj
    have hk := g.half
    have hp := g.positive
    apply hd.recover (by omega : 0<a-k) (by omega)
    rw [← eval_prefix (price_a ..) hv (g.price_Q b) h₀]
    exact X_pow_dvd_iff.mp hh j hj

theorem Opening.recover_band (g : Opening a m s c k w H l h u v x y) (b : Fin m)
    (hh : CostLow (freePrice a k) n (subst a (-tailQ (x b)) F))
    (hB : Band d a F) : CostLow (freePrice a k) n F :=
  g.recover b hh fun _ _ => ⟨d,part_interval _ _ hB.1,part_upper _ _ hB.2⟩

theorem Opening.derivative_band (g : Opening a m s c k w H l h u v x y) (hr : r ≤ a) :
    Band ((m-1)*a+s-r) a (pderiv r (core l h)) := by
  have hm := g.three
  have ht : a ≤ (m-1)*a := Nat.le_mul_of_pos_left a (by omega)
  have he : m*a=(m-1)*a+a := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have hv := g.core_low.pd r
  rw [map_zero] at hv
  exact ⟨hv.mono (by omega),(pd_bound (core_high g.toPair) r).trans (by omega)⟩

end StanleyM3.Cross
