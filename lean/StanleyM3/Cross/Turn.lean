module
public import StanleyM3.Cross.Conic

/-! Use reciprocal rotations on the two square-root branches.
This yields relations on the original nodes and weights without choosing
a real embedding. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Moments (Quadratic turn vertex axis alpha)
variable {K : Type} [Field K] [CharZero K] {m : ℕ} {b : Fin m → K}
  {i j : Fin m} {q : K[X]} {t ζ η : K}

theorem spin (h : Quadratic b q) (ht : t^2=q.coeff 2) (hr : turn b t i j=ζ) :
    t*(b j-axis q)+alpha b j=ζ*(t*(b i-axis q)+alpha b i) := by
  rw [← h.vertex_eq ht j,← h.vertex_eq ht i,h.rotate ht i j,hr]
  ring

theorem spin_both (h : Quadratic b q) (ht : t^2=q.coeff 2)
    (hr : turn b t i j=ζ) (he : ζ*η=1) :
    (t*(b j-axis q)+alpha b j=ζ*(t*(b i-axis q)+alpha b i)) ∧
    (t*(b j-axis q)-alpha b j=η*(t*(b i-axis q)-alpha b i)) := by
  have ht' : (-t)^2=q.coeff 2 := by rw [neg_sq,ht]
  have hn : turn b (-t) i j=η := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul (he.trans_ne one_ne_zero))
    rw [he,← hr]
    by_cases hi : i=j
    · rw [(h.turn_eq_one ht).mpr hi,(h.turn_eq_one ht').mpr hi,one_mul]
    have hp : Moments.slope b i j+t ≠ 0 := by
      simpa only [sub_neg_eq_add] using h.den_ne ht' hi
    rw [turn,turn,ite_eq_right hi,ite_eq_right hi,sub_neg_eq_add,← sub_eq_add_neg,
      div_mul_div_comm,mul_comm (Moments.slope b i j-t),div_self (mul_ne_zero hp (h.den_ne ht hi))]
  refine ⟨spin h ht hr,?_⟩
  linear_combination -spin h ht' hn

theorem half_change (h : Quadratic b q) (ht : t^2=q.coeff 2)
    (hζ : ζ^m=1) (hη : η^m=1) (he : ζ*η=1) (hs : ζ+η=1) (i : Fin m) :
    ∃ j u, alpha b j + alpha b u = alpha b i := by
  obtain ⟨j,hj⟩ := h.turn_onto ht i hζ
  obtain ⟨u,hu⟩ := h.turn_onto ht i hη
  obtain ⟨h₁,h₂⟩ := spin_both h ht hj he
  obtain ⟨h₃,h₄⟩ := spin_both h ht hu ((mul_comm _ _).trans he)
  refine ⟨j,u,?_⟩
  linear_combination (h₁-h₂+h₃-h₄)/2 + alpha b i*hs

theorem six_weights [IsAlgClosed K] (h : Quadratic b q) (hm : m=6) (i : Fin m) :
    ∃ j u, alpha b j+alpha b u=alpha b i := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (q.coeff 2) zero_lt_two
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3:K) zero_lt_two
  let ζ := (1+u)/2
  let η := (1-u)/2
  have hp : ζ*η=1 := by unfold ζ η;linear_combination -hu/4
  have hs : ζ+η=1 := by unfold ζ η;ring
  have hc (x y : K) (hp : x*y=1) (hs : x+y=1) : x^m=1 := by
    have hz : x^2-x+1=0 := by linear_combination x*hs-hp
    rw [hm]
    linear_combination (x^4+x^3-x-1)*hz
  exact half_change h ht (hc _ _ hp hs) (hc _ _ ((mul_comm _ _).trans hp)
    ((add_comm _ _).trans hs)) hp hs i

theorem quarter_turn (h : Quadratic b q) (ht : t^2=q.coeff 2) (hz : ζ^2= -1)
    (hr : turn b t i j=ζ) :
    i ≠ j ∧ t*(b j-axis q)=ζ*alpha b i ∧ alpha b j=ζ*t*(b i-axis q) := by
  obtain ⟨h₁,h₂⟩ := spin_both h ht hr (η:= -ζ) (by rw [mul_neg,← sq,hz,neg_neg])
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [← hr,(h.turn_eq_one ht).mpr e] at hz
    norm_num at hz
  · linear_combination (h₁+h₂)/2
  linear_combination (h₁-h₂)/2

theorem four_weights [IsAlgClosed K] (h : Quadratic b q) (hm : m=4) (i : Fin m) :
    ∃ j u, i ≠ j ∧ i ≠ u ∧ alpha b u= -alpha b j ∧
      (b i-b j)*(alpha b i-alpha b j)+(b i-b u)*(alpha b i+alpha b j)=0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (q.coeff 2) zero_lt_two
  obtain ⟨ζ,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) zero_lt_two
  have hp (η : K) (he : η^2 = -1) : η^m=1 := by
    rw [hm,show 4=2*2 by decide,pow_mul,he,neg_sq,one_pow]
  have hz' : (-ζ)^2= -1 := by rw [neg_sq,hz]
  obtain ⟨j,hj⟩ := h.turn_onto ht i (hp _ hz)
  obtain ⟨u,hu⟩ := h.turn_onto ht i (hp _ hz')
  obtain ⟨hi,h₁,h₂⟩ := quarter_turn h ht hz hj
  obtain ⟨hi',h₃,h₄⟩ := quarter_turn h ht hz' hu
  refine ⟨j,u,hi,hi',by linear_combination h₄+h₂,?_⟩
  apply mul_left_cancel₀ (h.root_ne ht)
  rw [mul_zero]
  linear_combination -(alpha b i-alpha b j)*h₁ - (alpha b i+alpha b j)*h₃ +
    2*ζ*alpha b i*h₂ + 2*alpha b i*t*(b i-axis q)*hz

theorem six_base (h : Quadratic b q) (hm : m=6) (i : Fin m) :
    ∃ j u, alpha b j+alpha b u=alpha b i := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨j,u,he⟩ := six_weights (h.map φ) hm i
  refine ⟨j,u,φ.injective ?_⟩
  rw [map_add,Moments.alpha_map,Moments.alpha_map,Moments.alpha_map]
  exact he

theorem four_base (h : Quadratic b q) (hm : m=4) (i : Fin m) :
    ∃ j u, i ≠ j ∧ i ≠ u ∧ alpha b u= -alpha b j ∧
      (b i-b j)*(alpha b i-alpha b j)+(b i-b u)*(alpha b i+alpha b j)=0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨j,u,hj,hu,ho,he⟩ := four_weights (h.map φ) hm i
  refine ⟨j,u,hj,hu,φ.injective ?_,φ.injective ?_⟩
  · rw [map_neg,Moments.alpha_map,Moments.alpha_map];exact ho
  simp only [map_add,map_sub,map_mul,map_zero,Moments.alpha_map]
  exact he

end StanleyM3.Cross
