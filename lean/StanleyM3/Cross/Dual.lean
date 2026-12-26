module
public import StanleyM3.Cross.Trace

/-! Moment bounds and interpolation over the original coefficient ring.
Products of two dual vectors, multiplied by the nodal denominators,
gain the sum of the two precisions. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {m n w e j : ℕ} {L U V W : Fin m → R} {A : R}

theorem Dual.scale (h : Dual w L U) (ha : Agree n A 0) :
    Dual (w+n) L (fun i => U i*A) := by
  intro j
  have hv := (h j).vanish_mul ha
  rw [sum_mul] at hv
  simp_rw [mul_right_comm _ _ A] at hv
  exact hv

theorem Dual.mul (h : Dual w L U) (A : R) : Dual w L (fun i => U i*A) :=
  h.scale (n:=0) (fun _ h => by omega)

theorem Dual.add (h : Dual w L U) (g : Dual w L V) :
    Dual w L (fun i => U i+V i) := by
  intro j
  simp only [add_mul,sum_add_distrib]
  exact (h j).vanish_add (g j)

theorem Dual.sub (h : Dual w L U) (g : Dual w L V) :
    Dual w L (fun i => U i-V i) := by
  intro j
  simp only [sub_mul,sum_sub_distrib]
  simpa using (h j).sub (g j)

theorem Dual.bound (h : Dual w L U) (hn : n ≤ w) : Dual n L U :=
  fun i => (h i).mono hn

theorem Dual.pow (h : Dual w L U) (k : ℕ) : Dual w L (fun i => U i*L i^k) := by
  intro j
  simpa only [pow_add,mul_assoc] using h (k+j)

theorem Dual.linear_mul (h : Dual w L U) (A : R) : Dual w L (fun i => U i*(L i-A)) := by
  simpa only [pow_one,mul_sub] using (h.pow 1).sub (h.mul A)

theorem Dual.no_power (h : Dual w L U) : Agree w (∑ i,U i) 0 := by
  simpa only [pow_zero,mul_one] using h 0

theorem Dual.cancel (h : Dual (w+n) L (fun i => U i*A)) (ha : Starts n A) :
    Dual w L U := by
  intro j
  have hh := h j
  simp_rw [mul_right_comm _ A,← sum_mul] at hh
  exact cancel_weight ha hh

def nodal (L : Fin m → R) (i : Fin m) := ∏ j ∈ univ.erase i,(L i - L j)

open HighCol (diff)

theorem Dual.erase (h : Dual w L U) (S : Finset (Fin m)) :
    Dual w L (fun i => U i * ∏ j ∈ S, (L i-L j)) := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S hi ih =>
    simpa only [prod_insert hi,mul_left_comm,mul_comm,mul_assoc] using ih.linear_mul (L i)

theorem dual_nodal (h : Dual w L U) (g : Dual n L V) (S : Finset (Fin m)) :
    Agree (w+n) (∑ i,∑ j,U i*V j*diff (Lagrange.nodal S L) (L i) (L j)) 0 := by
  induction S using Finset.induction_on generalizing U with
  | empty => simp [Agree.refl]
  | @insert t S ht ih =>
    have h₁ := ih (h.linear_mul (L t))
    have h₂ := h.no_power.vanish_mul (g.erase S).no_power
    rw [sum_mul] at h₂
    simp_rw [mul_sum] at h₂
    have hh := h₁.vanish_add h₂
    simp only [← sum_add_distrib] at hh
    convert hh using 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [Lagrange.nodal_insert_eq_nodal ht,HighCol.diff_mul,eval_sub,eval_X,eval_C,
      Lagrange.eval_nodal,sub_eq_add_neg X (C (L t)),← map_neg,HighCol.diff_affine]
    ring

theorem nodal_delta (L : Fin m → R) (i j : Fin m) :
    diff (Lagrange.nodal univ L) (L i) (L j) =
      if j=i then nodal L i else 0 := by
  rw [HighCol.diff_spec _ (Lagrange.nodal (univ.erase j) L) _ _ (by
    rw [Lagrange.eval_nodal_at_node (mem_univ j),map_zero,sub_zero,
      Lagrange.nodal_eq_mul_nodal_erase (mem_univ j)]),Lagrange.eval_nodal]
  by_cases he : j=i
  · subst j;rw [ite_eq_left rfl];rfl
  rw [ite_eq_right he]
  exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩) (sub_self _)

theorem Dual.transfer (h : Dual w L U) (g : Dual n L V) :
    Dual (w+n) L (fun i => U i*V i*nodal L i) := by
  intro k
  have hs := dual_nodal (h.pow k) g univ
  simp only [nodal_delta,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hs
  convert hs using 1
  exact sum_congr rfl fun i _ => by ring

end StanleyM3.Cross
