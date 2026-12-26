module
public import StanleyM3.M3.Book

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (cost_partial)
open StanleyM3.Path (number number_coeff packing)
variable {d : ℕ → ℕ}

theorem part_constant (d : ℕ → ℕ) (F : R) :
    MvPolynomial.constantCoeff (part d 0 F) = MvPolynomial.constantCoeff F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [part,cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G hf hg =>
    rw [part,map_add,coeff_add,map_add,map_add];exact congrArg₂ (·+·) hf hg
  | mul_X F j _ =>
    rw [part,Pairing.cost_mul_p]
    split <;> simp [p]

theorem part_eq_const (d : ℕ → ℕ) (F : R)
    (hv : ∀ i, d i = 0 → pderiv i F = 0) :
    part d 0 F = MvPolynomial.C (MvPolynomial.constantCoeff F) := by
  rw [← part_constant d F,MvPolynomial.constantCoeff_eq,← MvPolynomial.vars_eq_empty_iff_eq_C]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  apply avoids
  rw [part,cost_partial]
  split
  · rename_i h
    rw [hv i (by omega),map_zero,coeff_zero]
  rfl

theorem Free.low (hd : Free a k d) (h : (wt F).natDegree < a-k) :
    part d 0 F = MvPolynomial.C (MvPolynomial.constantCoeff F) := by
  apply part_eq_const
  intro i hi;apply Connected.pderiv_of_degree
  by_cases h₁ : i=a
  · omega
  by_cases h₂ : i=a-k
  · omega
  have := hd.other i h₁ h₂;omega

theorem Free.affine (hd : Free a k d) (h : (wt F).natDegree ≤ a) (ht : pderiv a F = 0) :
    part d 0 F = MvPolynomial.C (MvPolynomial.constantCoeff F) +
      MvPolynomial.C (MvPolynomial.constantCoeff (pderiv (a-k) F))*p (a-k) := by
  have hp := hd.pos
  have hh := hd.half
  let C₀ : R := MvPolynomial.C (MvPolynomial.constantCoeff (pderiv (a-k) F))
  let G := part d 0 F - C₀*p (a-k)
  have he : G.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    apply avoids
    unfold G C₀
    rw [map_sub,pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add,part,cost_partial]
    by_cases h₀ : i=a-k
    · subst i
      rw [hd.z,ite_eq_left le_rfl,p,pderiv_X_self,mul_one]
      exact sub_eq_zero.mpr (hd.low ((pd_bound h (a-k)).trans_lt (by omega)))
    rw [p,pderiv_X_of_ne (Ne.symm h₀),mul_zero,sub_zero]
    by_cases h₁ : i=a
    · subst i;rw [ht];simp
    rw [ite_eq_right (hd.other i h₁ h₀).not_ge]
  have hv := MvPolynomial.vars_eq_empty_iff_eq_C.mp he
  rw [← MvPolynomial.constantCoeff_eq] at hv
  have hc : MvPolynomial.constantCoeff G = MvPolynomial.constantCoeff F := by
    rw [show G = part d 0 F - C₀*p (a-k) from rfl,map_sub,part_constant,map_mul]
    simp [p]
  rw [hc] at hv
  exact sub_eq_iff_eq_add.mp hv

theorem Free.tail (hd : Free a k d) (hx : x.order = a) :
    part d 0 (tailQ x) = origin a k (number x (a-k)) := by
  have ha := hd.pos
  have hh := hd.half
  have hb : (wt (tailQ x)).natDegree ≤ a := by
    rw [tailQ,hx,map_sub,wt_p]
    exact (natDegree_sub_le ..).trans (max_le ((bounds x).1.trans_eq hx)
      (natDegree_C_mul_X_pow_le ..))
  rw [hd.affine hb (by rw [tailQ,hx,map_sub,top_deriv hx,p,pderiv_X_self,sub_self]),
    slope_tail hx (by omega : a-k < a),slope,Centroid.single_deriv,Centroid.coeff_Q,
    tailQ,map_sub,Centroid.constant_Q]
  simp [p,origin,number,Path.countOrder,hx,show a-k ≠ a by omega]

end StanleyM3.M3
