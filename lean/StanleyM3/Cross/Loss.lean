module
public import StanleyM3.Cross.Trial

/-! Choose the least contact loss in the new paired column. It is
strictly larger than at the current record, and applies to every pair
of distinct rows by the determinant estimate. -/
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
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Trial a m s c k w H J d e δ l h u v x y W P)

include p₀

theorem Trial.identify (hz : z ∈ l+h) (hz' : z' ∈ l+h)
    (he : Agree δ (slope (a-J-δ) z) (slope (a-J-δ) z')) :
    underneath J δ z=underneath J δ z' := by
  have hv := (p₀.transfer hz p₀.beyond).mono (Nat.le_add_left δ d)
  have hw := (p₀.transfer hz' p₀.beyond).mono (Nat.le_add_left δ d)
  have h₀ := (hv.symm.trans he).trans (hw.trans
    (((p₀.trunks hz' hz).mono p₀.short).mul (Agree.refl _ _)))
  rw [mul_comm (product z J),mul_comm (product z J)] at h₀
  have hh := h₀.cancel (off_start _)
  have hp := p₀.change.prior z hz z' hz'
  have hm := hp.mark_test p₀.distance (p₀.lower_half.trans_eq (p₀.below_order hz).symm)
    ((p₀.below_common hz hz').mono p₀.short)
  exact (code_eq_iff.mp (hm.mp hh)).2 (p₀.change.present _ hz)

theorem Trial.raised (hr : Controlled a k (a-J-δ) n x y) : H-e<n := by
  by_contra! he
  apply p₀.change.varying
  apply p₀.cross_common
  intro z hz z' hz'
  obtain ⟨i,rfl⟩ := p₀.paired.cover_left hz
  obtain ⟨t,rfl⟩ := p₀.paired.cover_right hz'
  rw [← p₀.matched_types]
  by_cases hi : i=t
  · rw [hi]
  have hh := (p₀.drop_bounds hi).1
  have ht := p₀.short
  exact p₀.identify (p₀.left_mem i) (p₀.left_mem t) ((hr.bound i t hi).mono (by omega))

theorem Trial.loss :
    ∃ n, H-e<n ∧ n<H ∧ Controlled a k (a-J-δ) n x y ∧
      ∀ i t : Fin m,i ≠ t →
        Starts (heights k x i t-n) (slope (a-J-δ) (x i)-slope (a-J-δ) (x t)) := by
  let r := a-J-δ
  have hh : ∃ n, Controlled a k r n x y := by
    refine ⟨k,p₀.endpoint.trans_lt p₀.beyond,by unfold r;omega,p₀.precise,?_⟩
    intro i t hi j hj
    have := (p₀.between hi).2
    omega
  let n := Nat.find hh
  have hr : Controlled a k r n x y := Nat.find_spec hh
  have hp := p₀.raised hr
  have hn : 0<n := Nat.zero_lt_of_lt hp
  have he : ∃ b t : Fin m, t ≠ b ∧ ¬Agree (heights k x t b-(n-1))
      (slope r (x t)) (slope r (x b)) := by
    by_contra! h
    exact Nat.find_min hh (show n-1<n by omega)
      ⟨hr.low,hr.high,hr.pairs,fun i j h₁ => h j i h₁⟩
  obtain ⟨b,t,ht,ht'⟩ := he
  have hb : n ≤ heights k x t b := by
    by_contra! h
    apply ht'
    intro i hi
    omega
  have hs : Starts (heights k x t b-n) (slope r (x t)-slope r (x b)) := by
    refine ⟨agree_sub.mpr (hr.bound t b ht),?_⟩
    intro h₀
    apply ht'
    intro i hi
    by_cases h : i=heights k x t b-n
    · rw [h];exact sub_eq_zero.mp (by rwa [← layer_sub])
    exact hr.bound _ _ ht _ (by omega)
  have h₀ (i j : Fin m) (h : i ≠ j) := (hr.accelerate p₀.toOpening ht hb hs i j h).2
  refine ⟨n,hp,?_,hr,h₀⟩
  obtain ⟨u,v,hu,hv⟩ := p₀.achieved
  have h₁ := (h₀ u v hu).2
  by_contra! hv'
  rw [heights,← hv,Nat.sub_eq_zero_of_le hv',layer_sub] at h₁
  exact h₁ (sub_eq_zero.mpr ((p₀.zero_slope (p₀.left_mem u)).trans
    (p₀.zero_slope (p₀.left_mem v)).symm))

end StanleyM3.Cross
