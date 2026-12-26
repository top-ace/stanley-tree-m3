module
public import StanleyM3.GeoRows.Minor

/-! Evaluating the initial minor at one detects variation of the first
omitted coefficient.  If it is constant, keep the entire polynomial
instead, to detect an affine column in the path products. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

variable {A Z : Fin m → T}

theorem affine_mod (hl : ∀ i j, Van k (A i-A j))
    (hm : ∀ b t i : Fin m, ∀ n<δ, (A i-A b).coeff (k+n) * (A t-A b).coeff k =
      (A t-A b).coeff (k+n) * (A i-A b).coeff k)
    (hv : ¬constantAt A k) :
    ∃ P : T, ∀ i j, Van (k+δ) ((A i-A j)-X^k*C ((A i).coeff k-(A j).coeff k)*P) := by
  unfold constantAt at hv
  push Not at hv
  obtain ⟨t,b,ht⟩ := hv
  have hn : (A t-A b).coeff k ≠ 0 := by rw [coeff_sub];exact sub_ne_zero.mpr ht
  obtain ⟨R,hR⟩ := (hl t b).dvd
  refine ⟨R*C ((A t-A b).coeff k)⁻¹,fun i j => ?_⟩
  rw [show X^k*C ((A i).coeff k-(A j).coeff k)*(R*C ((A t-A b).coeff k)⁻¹) =
    (A t-A b)*C ((A i).coeff k-(A j).coeff k)*C ((A t-A b).coeff k)⁻¹ by
      rw [hR];ring]
  apply X_pow_dvd_iff.mpr
  intro r hr
  rw [coeff_sub,coeff_mul_C,coeff_mul_C]
  by_cases hp : r<k
  · rw [(hl i j).at_zero hp,(hl t b).at_zero hp,zero_mul,zero_mul,sub_self]
  have hh (u) := hm b t u (r-k) (by omega)
  have he : (A i-A j).coeff r * (A t-A b).coeff k =
      (A t-A b).coeff r * ((A i).coeff k-(A j).coeff k) := by
    simp only [show k+(r-k)=r by omega,coeff_sub] at hh ⊢
    linear_combination hh i - hh j
  rw [← he,mul_inv_cancel_right₀ hn,sub_self]

theorem affine_column (hl : ∀ i j, Van k (A i-A j))
    (hm : ∀ b t i : Fin m, ∀ n<δ, C ((A i-A b).coeff (k+n)) * (Z t-Z b) =
      C ((A t-A b).coeff (k+n)) * (Z i-Z b))
    (hv : ¬∀ i j, Van (k+δ) (A i-A j)) : oneColumn Z := by
  have hh : ∃ t b n, n<δ ∧ (A t-A b).coeff (k+n) ≠ 0 := by
    by_contra! h
    apply hv
    intro i j
    apply X_pow_dvd_iff.mpr
    intro r hr
    by_cases hp : r<k
    · exact (hl i j).at_zero hp
    simpa only [show k+(r-k)=r by omega] using h i j (r-k) (by omega)
  obtain ⟨t,b,n,hn,ht⟩ := hh
  refine ⟨fun i => (A i).coeff (k+n), (Z t-Z b)*C ((A t-A b).coeff (k+n))⁻¹,fun i j => ?_⟩
  have he : C ((A i).coeff (k+n)-(A j).coeff (k+n)) * (Z t-Z b) =
      C ((A t-A b).coeff (k+n)) * (Z i-Z j) := by
    have hi := hm b t i n hn
    have hj := hm b t j n hn
    simp only [coeff_sub,map_sub] at hi hj ⊢
    linear_combination hi - hj
  rw [mul_right_comm, mul_comm (Z t-Z b),he,mul_comm _ (Z i-Z j),mul_assoc,
    ← map_mul,mul_inv_cancel₀ ht,map_one,mul_one]

variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem theta_at_one (ξ : ℚ) (b i : Fin m) :
    (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b).eval 1 =
      (Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x b).coeff k := by
  rw [initial_mark q,eval_add,point_eval q,zero_add,eval_mul,eval_pow,eval_X,one_pow,one_mul,
    eval_C,coeff_sub]

theorem vary (ξ : ℚ) (hv : ¬constantAt (Arow (fun _ => ξ) x) k) :
    ∃ P : T, ∀ i j, Van (k+δ) ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x j)-
      X^k*C ((Arow (fun _ => ξ) x i).coeff k-(Arow (fun _ => ξ) x j).coeff k)*P) := by
  refine affine_mod (difference q ξ) ?_ hv
  intro b t i n hn
  have he := mapped_minor q ξ b t i (evalRingHom 1) (by simp)
    (by simp only [coe_evalRingHom,point_eval q,zero_mul]) hn
  simpa only [coe_evalRingHom,eval_C,theta_at_one q] using he

theorem earlier (ξ : ℚ) (hc : constantAt (Arow (fun _ => ξ) x) k)
    (hv : ¬∀ i j, Van (k+δ) (Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x j)) :
    oneColumn (pointAt (fun _ => ξ) x k) := by
  have hh (i j : Fin m) :
      Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x j =
        pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k j := by
    rw [initial_mark q,hc i j,sub_self,map_zero,mul_zero,add_zero]
  refine affine_column (difference q ξ) ?_ hv
  intro b t i n hn
  have he := mapped_minor q ξ b t i (RingHom.id T) X_ne_zero
    (by rw [hh,hh,mul_comm]) hn
  rw [hh,hh] at he
  exact he

end StanleyM3.GeoRows
