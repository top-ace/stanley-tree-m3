module
public import StanleyM3.HFT.IntegralTree

@[expose] public section
noncomputable section
namespace StanleyM3.HFT
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}
open IntegralTree

/-- No nonunit integer divides all coefficients, including any integer
content. The rational polynomial and its representative are associates. -/
def PrimitiveRep (f : R) (F : Z) : Prop :=
  Associated f (embed F) ∧ ∀ n : ℤ, MvPolynomial.C n ∣ F → IsUnit n

theorem proportional {a b : R} (h : Associated b a) :
    ∃ c : ℚ, c ≠ 0 ∧ a = MvPolynomial.C c*b := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨c,hc,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c,hc.ne_zero,by rw [← hu,e,mul_comm]⟩

theorem primitive_U (h : Associated f x.U) : PrimitiveRep f (Uz x) := by
  refine ⟨by rw [embed_U]; exact h,fun n hn => ?_⟩
  obtain ⟨A,e⟩ := hn
  have h₁ := pure_Uz x
  rw [e,MvPolynomial.coeff_C_mul] at h₁
  exact isUnit_of_dvd_one ⟨_,h₁.symm⟩

theorem primitive_sign (h : Associated f x.U) {F : Z} (hF : PrimitiveRep f F) :
    (F = Uz x ∨ F = -Uz x) ∧ (F.coeff (Finsupp.single 1 x.order) = 1 ∨
      F.coeff (Finsupp.single 1 x.order) = -1) := by
  obtain ⟨c,_,e⟩ := proportional (h.symm.trans hF.1)
  let n := F.coeff (Finsupp.single 1 x.order)
  have hn : (n:ℚ) = c := by
    unfold n
    rw [← coeff_embed,e,MvPolynomial.coeff_C_mul,pure_coeff_U,mul_one]
  have he : F = MvPolynomial.C n * Uz x := by
    apply injective
    rw [map_mul,embed_U,e,show embed (MvPolynomial.C n) = MvPolynomial.C c from
      (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C hn)]
  have hs := Int.isUnit_iff.mp (hF.2 n ⟨_,he⟩)
  refine ⟨?_,hs⟩
  rcases hs with hs|hs
  · left; rw [he,hs,map_one,one_mul]
  right; rw [he,hs,map_neg,map_one,neg_one_mul]

/-- The Homogeneous Factor Theorem. In particular, the order of the
witness is the greatest index occurring in f. No bag, index or bound on
the order is assumed. -/
theorem theorem_HFT (hne : x ≠ y) (he : x.order = y.order) (hi : Irreducible f)
    (hh : ∃ d, 0 < d ∧ Pure d f) (hd : f ∣ x.P-y.P) :
    ∃ z : RTree, Factor f z.order ∧ Associated f z.U ∧
      (∃ c : ℚ, c ≠ 0 ∧ f = MvPolynomial.C c*z.U) ∧
      PrimitiveRep f (Uz z) ∧
      ∀ F : Z, PrimitiveRep f F →
        (F = Uz z ∨ F = -Uz z) ∧
        (F.coeff (Finsupp.single 1 z.order) = 1 ∨ F.coeff (Finsupp.single 1 z.order) = -1) := by
  obtain ⟨r,hf⟩ := index_of_dvd hne he hi hh hd
  obtain ⟨z,ho,hz⟩ := all_indices hf hne he hd
  exact ⟨z,ho.symm ▸ hf,hz,proportional hz.symm,primitive_U hz,fun _ h => primitive_sign hz h⟩

end StanleyM3.HFT
