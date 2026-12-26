module
public import StanleyM3.Interpolation.Jet

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}
variable [CharZero F]
variable {p : (LaurentSeries F)[X]} {D B : Fin m → LaurentSeries F}

theorem jet_affine {z : PowerSeries F} (hn : 0<n) (hp : P.natDegree < m)
    (h0 : P.eval 0 = 0) (hz : red F z ≠ 0) (hh : H.map (jet F n) = C (jet F n z))
    (hv : ∀ l,1 ≤ l → t F^n ∣ (action x H P).coeff l) :
    ∃ V : (PowerSeries F)[X], P=C (P.coeff 1)*X + C (t F^n)*V := by
  have hc := high_coefficients hn hp hz hh hv
  have hp' : P.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  have he : (P - C (P.coeff 1)*X).map (jet F n) = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,sub_eq_zero]
    conv_lhs => rw [(P.map _).as_sum_range_C_mul_X_pow' (show _ < 2 by omega)]
    simp only [sum_range_succ,sum_range_zero,coeff_map,hp',map_zero,zero_mul,pow_one,
      zero_add]
  obtain ⟨V,hV⟩ := (jet_poly_zero _ _).mp he
  exact ⟨V,by rw [← hV,add_sub_cancel]⟩

theorem affine_jet {z : PowerSeries F} (hn : 0<n) (hx : Function.Injective x) (hx0 : x i=0)
    {b : Fin m → PowerSeries F} (hb0 : b i=0)
    (hH : H.map (red F) = C a) (ha : a ≠ 0)
    (hd : row (fun i => inc F (x i)) D = H.map (inc F))
    (hv : variation (fun i => inc F (x i)) D (fun i => inc F (b i)) = Q.map (inc F))
    (hz : red F z ≠ 0) (hh : H.map (jet F n) = C (jet F n z))
    (hq : ∀ l,1 ≤ l → t F^n ∣ Q.coeff l) :
    ∃ (l₁ : PowerSeries F) (V : (PowerSeries F)[X]),
      (C l₁*X+C (t F^n)*V).natDegree<m ∧
      ∀ j, b j = l₁*x j + t F^n*V.eval (x j) := by
  obtain ⟨P,hp,hb⟩ := integral hx hH ha hd hv ⟨i,b i,rfl⟩
  have he : action x H P = Q := by
    apply inc_polynomial
    rw [map_action,← hd,action_row _ _ (fun j => inc F (b j)) _ (fun j => by rw [eval_map_apply,hb j]) i.pos,hv]
  have h0 : P.eval 0 = 0 := by
    simpa only [hx0,hb0] using inc_injective (hb i)
  obtain ⟨V,hV⟩ := jet_affine (x:=x) hn hp h0 hz hh (by rw [he];exact hq)
  refine ⟨P.coeff 1,V,by rw [← hV];exact hp,?_⟩
  intro j
  have ht := (inc_injective (hb j)).symm
  conv_rhs at ht => rw [hV]
  simpa only [eval_add,eval_mul,eval_C,eval_X] using ht

end StanleyM3.Interpolation
