module
public import StanleyM3.Interpolation.Clearing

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

/-- Integrality only needs a marked node, not distinct residue classes. -/
theorem integral_action (hH : H.map (red F) = C a) (ha : a ≠ 0)
    (hp : p.natDegree < m)
    (hQ : action (fun i => inc F (x i)) (H.map (inc F)) p = Q.map (inc F))
    (hb : ∃ y z : PowerSeries F, p.eval (inc F y) = inc F z) :
    ∃ P : (PowerSeries F)[X], P.map (inc F) = p := by
  obtain ⟨n,P,hP,hn,hr⟩ := minimally_clear p
  rcases Nat.eq_zero_or_pos n with h|h
  · exact ⟨P,by simpa only [h,pow_zero,map_one,one_mul] using hP⟩
  obtain ⟨y,z,hz⟩ := hb
  have hu : action x H P = C (t F^n) * Q := by
    apply inc_polynomial
    rw [map_action,hP,action_C_mul,hQ,Polynomial.map_mul,map_C,map_pow (inc F)]
  have hv : action (fun i => red F (x i)) (C a) (P.map (red F)) = 0 := by
    rw [← hH,← map_action,hu,Polynomial.map_mul,map_C,map_pow,red_t,zero_pow h.ne',
      map_zero,zero_mul]
  have hf := constant_from_action _ ha (natDegree_map_le.trans_lt (hn.trans_lt hp)) hv
  have hy : P.eval y = t F^n*z := by
    apply inc_injective
    rw [← eval_map_apply,hP,eval_mul,eval_C,hz,map_mul,map_pow]
  have he := congrArg (Polynomial.eval (red F y)) hf
  rw [eval_map_apply,hy,map_mul,map_pow,red_t,zero_pow h.ne',zero_mul,eval_C] at he
  exact (hr h (hf.trans (by rw [← he,map_zero]))).elim

/-- Integral interpolation, including the case of repeated residues.
The columns D and B may be Laurent series. The one regular value of B
may be at an arbitrary node. -/
theorem integral (hx : Function.Injective x)
    (hH : H.map (red F) = C a) (ha : a ≠ 0)
    (hd : row (fun i => inc F (x i)) D = H.map (inc F))
    (hv : variation (fun i => inc F (x i)) D B = Q.map (inc F))
    (hb : ∃ i z, B i = inc F z) :
    ∃ P : (PowerSeries F)[X], P.natDegree < m ∧ ∀ i, inc F (P.eval (x i)) = B i := by
  obtain ⟨i,z,hz⟩ := hb
  have hm : 0<m := i.pos
  let y := fun j => inc F (x j)
  have hy : Set.InjOn y ↑(univ : Finset (Fin m)) :=
    (inc_injective.comp hx).injOn
  let L := Lagrange.interpolate univ y B
  have he : ∀ j,L.eval (y j) = B j :=
    fun j => Lagrange.eval_interpolate_at_node B hy (mem_univ j)
  have hl : L.natDegree < m := by
    have hh := Lagrange.degree_interpolate_lt B hy
    rw [card_univ,Fintype.card_fin] at hh
    by_cases h : L=0
    · rw [h,natDegree_zero];exact hm
    exact (natDegree_lt_iff_degree_lt h).mpr hh
  have hq : action y (H.map (inc F)) L = Q.map (inc F) := by
    rw [← hd,action_row _ _ _ _ he hm];exact hv
  obtain ⟨P,hP⟩ := integral_action (x:=x) hH ha hl hq ⟨x i,z,(he i).trans hz⟩
  refine ⟨P,?_,fun j => ?_⟩
  · rw [← natDegree_map_eq_of_injective inc_injective P,hP];exact hl
  rw [← eval_map_apply,hP]
  exact he j

end StanleyM3.Interpolation
