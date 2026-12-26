module
public import StanleyM3.Interpolation.Square

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {R S : Type*} [CommRing R] [CommRing S]
variable {x d b₀ : Fin m → R} {P Q H : R[X]}

/-- The differential expression in the quadratic interpolation proof. -/
def transport (P W : R[X]) := derivative W * derivative P + 2*W*derivative (derivative P)

def residual (P W : R[X]) := P*transport P W - W*(derivative P)^2

theorem derivative_at_node {a c : R} {T W : R[X]} (ha : P.eval a = 0)
    (hD : W*(derivative P)^2-C c*H^2=P*T) :
    (derivative P).eval a * (transport P W - T).eval a =
      2*c*H.eval a*(derivative H).eval a := by
  have hd := congrArg (fun p : R[X] => (derivative p).eval a) hD
  simp only [pow_two,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
    eval_sub,eval_mul,eval_add,eval_C,ha] at hd
  simp only [transport,eval_sub,eval_add,eval_mul,eval_ofNat]
  linear_combination hd

theorem cancel_derivative [IsDomain R] {a c : R} {T W : R[X]} (ha : P.eval a = 0)
    (hd : (derivative P).eval a ≠ 0) (hD : W*(derivative P)^2-C c*H^2=P*T) :
    (H*(transport P W-T)-2*W*derivative P*derivative H).eval a = 0 := by
  have ht := derivative_at_node ha hD
  have hw := congrArg (fun p : R[X] => p.eval a) hD
  simp only [eval_sub,eval_mul,eval_pow,eval_C,ha,zero_mul] at hw
  rw [eval_sub,eval_mul,eval_mul,eval_mul,eval_mul,eval_ofNat]
  apply mul_left_cancel₀ hd
  linear_combination H.eval a * ht - 2*(derivative H).eval a * hw


theorem transport_divides [IsDomain R] {c : R} {T W : R[X]} (hx : Function.Injective x)
    (hD : W*(derivative (nodes x))^2-C c*H^2=nodes x*T) :
    nodes x ∣ H*(transport (nodes x) W-T)-2*W*derivative (nodes x)*derivative H :=
  nodes_dvd hx fun i => cancel_derivative (eval_nodes x i) (eval_deriv_ne hx i) hD

theorem map_transport (g : R →+* S) (P W : R[X]) :
    (transport P W).map g = transport (P.map g) (W.map g) := by
  simp only [transport,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,derivative_map]

theorem residual_square {T W : R[X]} (h : W*(derivative P)^2=P*T)
    (hd : P ∣ transport P W-T) : P^2 ∣ residual P W := by
  rw [residual,h,← mul_sub,pow_two]
  exact mul_dvd_mul (dvd_refl _) hd

theorem reduce_transport {K : Type*} [Field K] {T W : R[X]} (g : R →+* K) {c : K}
    (hc : c ≠ 0) (hH : H.map g=C c)
    (hd : P ∣ H*(transport P W-T)-2*W*derivative P*derivative H) :
    P.map g ∣ transport (P.map g) (W.map g) - T.map g := by
  have hv := map_dvd (mapRingHom g) hd
  change P.map g ∣ (H*(transport P W-T)-2*W*derivative P*derivative H).map g at hv
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_transport,
    ← derivative_map,hH,derivative_C,mul_zero,sub_zero] at hv
  exact ((isUnit_iff_ne_zero.mpr hc).map C).dvd_mul_left.mp hv

theorem reduce_square {K : Type*} [Field K] {T W : R[X]} (g : R →+* K) {c : K} {r : R}
    (hc : c ≠ 0) (hH : H.map g=C c) (hr : g r=0) (hx : Function.Injective x)
    [IsDomain R] (hD : W*(derivative (nodes x))^2-C r*H^2=nodes x*T) :
    ((nodes x).map g)^2 ∣ residual ((nodes x).map g) (W.map g) := by
  refine residual_square ?_ (reduce_transport g hc hH (transport_divides hx hD))
  have he := congrArg (Polynomial.map g) hD
  simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_C,hr,map_zero,zero_mul,sub_zero,derivative_map] using he


theorem Residues.reduced_square {F : Type*} [Field F] {x d : Fin m → PowerSeries F}
    {z : PowerSeries F} {W H : (PowerSeries F)[X]} {Δ f : ℕ}
    (h : Residues x d H z Δ n) (he : ∀ i, W.eval (x i) = t F^f*d i^2) (hf : 0<f) :
    (nodes (fun i => red F (x i)))^2 ∣
      residual (nodes (fun i => red F (x i))) (W.map (red F)) := by
  obtain ⟨T,hT⟩ := h.square_dvd he
  rw [← map_nodes]
  exact reduce_square _ h.unit h.reduced
    (by rw [map_mul,map_pow,red_t,zero_pow hf.ne',zero_mul]) h.distinct hT

end StanleyM3.Interpolation
