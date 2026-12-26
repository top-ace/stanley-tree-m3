module
public import StanleyM3.Cross.AxisData

/-! A reduced pair of labels cannot have a sum or difference with zero
key if that combination divides a nontrivial profile difference. -/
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
open HFT.IntegralTree (Z key embed injective)
open HFT.Profiles (entries distinguish entries_pure labels)
variable {D G : Fin m → R}

theorem key_scaled {x y : RTree} {A : Z} {N : ℤ} (hN : N ≠ 0) (hne : x ≠ y)
    (ho : x.order=y.order)
    (hh : ∀ n, A ∣ N * (entries false x n - entries false y n)) : key A ≠ 0 := by
  have hu : IsUnit (N:R) := by
    rw [← show MvPolynomial.C (N:ℚ) = (N:R) by simp]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hN)).map _
  have hd (i) : embed A ∣ layer (x.P-y.P) i := by
    have hx := map_dvd embed (hh i)
    rw [map_mul,map_intCast,map_sub] at hx
    rw [layer_sub,← plain,← plain]
    exact (hu.dvd_mul_left).mp hx
  have hf : embed A ∣ x.P-y.P := by
    have hv : (wt (x.P-y.P)).natDegree < x.order := by
      rw [map_sub]
      exact (natDegree_sub_le ..).trans_lt (max_lt x.P_degree (y.P_degree.trans_eq ho.symm))
    rw [StanleyM3.expand hv]
    exact dvd_sum fun i _ => hd i
  have hn := sub_ne_zero.mpr (show x.P ≠ y.P from P_injective.ne hne)
  exact key_nonzero hne ho (layer_pure _ _) (starts hn).2 (hd _) hf

variable (q : Axes j k H x y D G)
include q

theorem Axes.labels {i t : Fin m} {A B : Z} (hAB : IsRelPrime A B)
    (he : embed A*D t = embed B*D i) (n : ℕ) :
    ∃ U : Z, changeZ x y i n=A*U ∧ changeZ x y t n=B*U := by
  have h₀ : A * changeZ x y t n = B * changeZ x y i n := by
    apply injective
    apply mul_right_cancel₀ (q.dnonzero i)
    rw [map_mul,map_mul,mul_assoc,mul_assoc,q.delta_Z i t n,mul_left_comm,he]
    ring
  have hA : embed A ≠ 0 := by
    intro hz
    rw [hz,zero_mul,eq_comm] at he
    have hv := (mul_eq_zero.mp he).resolve_right (q.dnonzero i)
    have ha := injective (hz.trans (map_zero _).symm)
    have hb := injective (hv.trans (map_zero _).symm)
    exact (hAB (dvd_iff_exists_eq_mul_left.mpr ⟨0,by simp [ha]⟩ : (0:Z) ∣ A)
      (by rw [hb])).ne_zero rfl
  obtain ⟨U,hU⟩ := (HFT.Profiles.labels hAB h₀).1
  refine ⟨U,hU,?_⟩
  apply mul_left_cancel₀ (fun e : A = 0 => hA (by rw [e,map_zero]))
  rw [h₀,hU,mul_left_comm]

theorem Axes.no_triple (hm : 3 ≤ m) (i t u : Fin m)
    (he : D i + D t = D u ∨ D i + D t = -D u) : False := by
  obtain ⟨A,B,hAB,h,hA,hB⟩ := q.normalize hm i t
  have hh (n : ℕ) : A+B ∣ changeZ x y u n := by
    obtain ⟨U,hU,hU'⟩ := q.labels hAB h n
    have hs : embed (changeZ x y i n + changeZ x y t n)*D i =
        embed (changeZ x y i n)*(D i+D t) := by
      rw [map_add,add_mul,q.delta_Z i t n,mul_add]
    rw [hU,hU',← add_mul] at hs
    rcases he with e|e
    · refine ⟨U,?_⟩
      apply injective
      apply mul_right_cancel₀ (q.dnonzero i)
      rw [hs,e,← hU,q.delta_Z]
    refine ⟨-U,?_⟩
    apply injective
    apply mul_right_cancel₀ (q.dnonzero i)
    rw [mul_neg,map_neg,neg_mul,hs,e,mul_neg,neg_neg,← hU,q.delta_Z]
  have hv := key_unit (v:=false) (q.separated hm u) ((q.right u).trans (q.left u).symm)
    (fun n _ _ => hh n)
  rw [map_add] at hv
  omega

end StanleyM3.Cross
