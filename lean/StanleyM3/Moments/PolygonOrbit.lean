module
public import StanleyM3.Moments.PolygonRoots
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Recovering a cyclic indexing from the slopes. A choice of square
root specifies the orientation of the indexing. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Polynomial Finset
variable {K F : Type*} [Field K] [Field F] {m : ℕ} {b : Fin m → K}
variable {q : K[X]} {t ζ : K}

def axis (q : K[X]) : K := -(q.coeff 1) / (2 * q.coeff 2)
def mean (b : Fin m → K) : K := (∑ i, b i) / (m : K)
def vertex (b : Fin m → K) (q : K[X]) (t : K) (i : Fin m) : K :=
  b i - axis q + alpha b i / t

theorem axis_map (φ : K →+* F) (q : K[X]) : φ (axis q) = axis (q.map φ) := by
  simp only [axis,map_div₀,map_mul,map_ofNat,map_neg,coeff_map]

theorem mean_map (φ : K →+* F) (b : Fin m → K) : φ (mean b) = mean (φ ∘ b) := by
  simp only [mean,map_div₀,map_sum,map_natCast,Function.comp_apply]

variable [CharZero K]

theorem Quadratic.axis_eq (h : Quadratic b q) : 2 * q.coeff 2 * axis q = -(q.coeff 1) :=
  mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.top_ne)

theorem Quadratic.vertex_eq (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i : Fin m) :
    t * vertex b q t i = t * (b i - axis q) + alpha b i := by
  rw [vertex,mul_add,mul_div_cancel₀ _ (h.root_ne ht)]

theorem Quadratic.rotate (h : Quadratic b q) (ht : t^2 = q.coeff 2) (i j : Fin m) :
    vertex b q t j = turn b t i j * vertex b q t i := by
  by_cases hij : i = j
  · rw [(h.turn_eq_one ht).mpr hij,one_mul,hij]
  rw [turn,ite_eq_right hij,div_mul_eq_mul_div,eq_div_iff (h.den_ne ht hij)]
  apply mul_left_cancel₀ (h.root_ne ht)
  linear_combination
    (slope b i j - t) * h.vertex_eq ht j - (slope b i j + t) * h.vertex_eq ht i +
    t * slope_mul h.inj hij + h.secant hij -
    (b i + b j - 2 * axis q) * ht + h.axis_eq

theorem Quadratic.orbit (h : Quadratic b q) (ht : t^2 = q.coeff 2) (hζ : IsPrimitiveRoot ζ m)
    (i : Fin m) : ∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m,
      vertex b q t (σ k) = ζ ^ k.val * vertex b q t i := by
  have hz (k : Fin m) : (ζ ^ k.val)^m = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  choose f hf using fun k => h.turn_onto ht i (hz k)
  have hi : Function.Injective f := by
    intro j k he
    exact Fin.ext (hζ.pow_inj j.isLt k.isLt ((hf j).symm.trans (he ▸ hf k)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun k => ?_⟩
  exact (h.rotate ht i (f k)).trans (congrArg (· * vertex b q t i) (hf k))

theorem Quadratic.mean_eq_axis (h : Quadratic b q) (ht : t^2 = q.coeff 2)
    (hζ : IsPrimitiveRoot ζ m) : mean b = axis q := by
  have hm := h.size
  obtain ⟨σ,hσ⟩ := h.orbit ht hζ ⟨0,by omega⟩
  have hs : ∑ i, vertex b q t i = 0 := by
    rw [← Equiv.sum_comp σ]
    simp_rw [hσ,← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k),hζ.geom_sum_eq_zero (by omega),zero_mul]
  have ha : ∑ i, alpha b i = 0 := by
    simpa only [pow_zero,mul_one,ite_eq_right (show m-1 ≠ 0 by omega)] using
      weighted_power h.inj (show 0 < m by omega)
  simp only [vertex,sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul,ha,zero_mul,
    add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [mean,div_eq_iff (Nat.cast_ne_zero.mpr (by omega)),mul_comm]
  exact sub_eq_zero.mp hs

end StanleyM3.Moments
