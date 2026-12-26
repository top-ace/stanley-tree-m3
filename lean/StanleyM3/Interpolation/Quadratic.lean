module
public import StanleyM3.Interpolation.Multiple
public import StanleyM3.Interpolation.ConicLift
@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}
variable {Δ f : ℕ} {z : PowerSeries F}

/-- A quadratic from the third moment (§6). The ring of regular
coefficients is over any field of characteristic zero. Clearing the
interpolant first is essential, since nodes may coalesce modulo t. -/
theorem quadinterp [CharZero F] (h : Residues x d H z Δ n)
    (hv : ∃ i j,red F (x i) ≠ red F (x j)) (hc : Cubic x d Δ n) :
    ∃ W Q V : (PowerSeries F)[X], W.natDegree < m ∧ (∀ i,W.eval (x i)=d i^2) ∧
      Q.natDegree ≤ 2 ∧ W=Q+C (t F^n)*V := by
  obtain ⟨f,W,hW,he,hr⟩ := h.square_exists
  have hd := h.square_test hc hW he
  have hf : f=0 := by
    by_contra! hn
    have hp := Nat.pos_of_ne_zero hn
    apply hr hp
    apply no_quadratic (x:=fun i => red F (x i)) h.size hv (h.square_degree hc hW he)
      _ (h.reduced_square he hp)
    intro i
    rw [eval_map_apply,he,map_mul,map_pow,red_t,zero_pow hn,zero_mul]
  obtain ⟨Q,V,hQ,hV⟩ := split_jet hd
  exact ⟨W,Q,V,hW,by simpa only [hf,pow_zero,one_mul] using he,hQ,hV⟩

/-- Over Q(ξ) the cubic moment test alone, with the original weighted row,
gives an opposite pair including the extra contact precision. -/
theorem opposite_from_cubic {x d : Fin m → Conic.O} {H : Conic.O[X]} {z : Conic.O}
    (h : Residues x d H z Δ n) (hv : ∃ i j,red _ (x i)≠red _ (x j))
    (hu : ∃ i,red _ (d i)≠0) (hc : Cubic x d Δ n) :
    ∃ i j,i≠j ∧ red _ (d i)≠0 ∧ ∃ r : ℕ,
      t _^r ∣ x i-x j ∧ PowerSeries.coeff r (x i-x j) ≠ 0 ∧ t _^(r+n) ∣ d i+d j := by
  obtain ⟨W,Q,V,_,hW,hQ,hV⟩ := quadinterp h hv hc
  exact coniclift h hv hu hW hQ hV

end StanleyM3.Interpolation
