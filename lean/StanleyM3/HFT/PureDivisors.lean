module
public import StanleyM3.HFT.BarSpecialization

@[expose] public section
noncomputable section
namespace StanleyM3.HFT.IntegralTree
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}

theorem pure_dvd {g : R} (hg : Pure i g) (hne : g ≠ 0) (hd : f ∣ g) :
    Pure (wt f).natDegree f := by
  obtain ⟨b,rfl⟩ := hd
  have hw : ∀ a : R, a ≠ 0 → wt a ≠ 0 := by
    intro a ha h
    exact ha (by rw [← wt_one a,h,eval_zero])
  have hf := hw _ (left_ne_zero_of_mul hne)
  have hb := hw _ (right_ne_zero_of_mul hne)
  have ht : (wt f).natDegree = (wt f).natTrailingDegree := by
    have hl := natTrailingDegree_le_natDegree (wt f)
    have hl' := natTrailingDegree_le_natDegree (wt b)
    have hh : (wt (f*b)).natDegree = (wt (f*b)).natTrailingDegree := by
      rw [hg,natDegree_C_mul_X_pow i _ hne,C_mul_X_pow_eq_monomial]
      exact (natTrailingDegree_monomial hne).symm
    rw [map_mul,natDegree_mul hf hb,natTrailingDegree_mul hf hb] at hh
    omega
  have e : wt f = C (wt f).leadingCoeff * X^(wt f).natDegree := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · next h => rw [h,leadingCoeff]
    next h =>
      rcases lt_or_gt_of_ne h with h|h
      · exact coeff_eq_zero_of_lt_natTrailingDegree (h.trans_eq ht)
      exact coeff_eq_zero_of_natDegree_lt h
  have eq : f = (wt f).leadingCoeff := by
    simpa only [wt_one,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] using congrArg (eval 1) e
  exact e.trans (by rw [← eq])

theorem weight_pos (hne : x ≠ y) (he : x.order = y.order) (hi : Irreducible f)
    (hd : f ∣ x.P-y.P) : 0 < (wt f).natDegree := by
  by_contra! hz
  have hb := below_of_degree (show (wt f).natDegree < 1 by omega)
  have hm : f.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hh := (dvd_indices hne he hd _ hj).1
    rw [← hb (subst j 0) (fun i h => subst_ne _ (by omega)),subst,
      MvPolynomial.aeval_eq_bind₁] at hj
    obtain ⟨k,_,hk⟩ := MvPolynomial.mem_vars_bind₁ _ _ hj
    by_cases h : k = j <;> simp [h,p,Ne.symm] at hk
  have e := MvPolynomial.vars_eq_empty_iff_eq_C.mp hm
  have hn : f.coeff 0 ≠ 0 := fun hz => hi.ne_zero (by rw [e,hz,map_zero])
  exact hi.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)


def key : Z →+* ℤ := MvPolynomial.eval (fun i => if i = 1 then 1 else 0)
def point : R →+* ℚ := (MvPolynomial.eval (fun _ => 1)).comp (cut 1).toRingHom

theorem key_embed (F : Z) : point (embed F) = (key F : ℚ) := by
  have h : point.comp embed = (Int.castRingHom ℚ).comp key := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [point,embed,key,cut ]
    intro i
    by_cases hi : i = 1
    · simp [point,embed,key,cut,hi,p]
    simp [point,embed,key,cut,p,hi,show ¬(1 ≤ i ∧ i ≤ 1) by omega]
  exact DFunLike.congr_fun h F

theorem key_U (x : RTree) : key (Uz x) = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [← key_embed,embed_U,point,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,cut_U_one,map_pow,MvPolynomial.eval_X,one_pow,Int.cast_one]

theorem factor_normal (hne : x ≠ y) (he : x.order = y.order) {g : R} (hg : Pure i g)
    (hn : g ≠ 0) (hd : f ∣ g) (hf : f ∣ x.P-y.P) :
    ∃ (a : ℚ) (F : Z), f = MvPolynomial.C a * embed F ∧ key F = 1 := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn (zero_dvd_iff.mp hd)).elim
  | h₂ f h =>
    obtain ⟨a,_,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    exact ⟨a,1,by rw [map_one,mul_one,e],map_one _⟩
  | h₃ b q _ hq ih =>
    obtain ⟨a,F,eb,ek⟩ := ih ((dvd_mul_left b q).trans hd) ((dvd_mul_left b q).trans hf)
    have hq' := (dvd_mul_right q b).trans hf
    obtain ⟨z,_,_,⟨c,_,eq⟩,_⟩ := theorem_HFT hne he hq.irreducible
      ⟨_,weight_pos hne he hq.irreducible hq',pure_dvd hg hn ((dvd_mul_right q b).trans hd)⟩ hq'
    exact ⟨c*a,Uz z*F,by rw [eb,eq,map_mul,map_mul,embed_U]; ring,
      by rw [map_mul,key_U,ek,one_mul]⟩


def shade : Z →+* ZMod 2 := (Int.castRingHom _).comp key

theorem parity_factor (hne : x ≠ y) (he : x.order = y.order) {g : R} (hg : Pure i g)
    (hn : g ≠ 0) {F : Z} (hd : embed F ∣ g) (hf : embed F ∣ x.P-y.P)
    (hs : shade F = 0) : rho (ZMod 2) F = 0 := by
  obtain ⟨a,G,he',hk⟩ := factor_normal hne he hg hn hd hf
  have ha : (key F:ℚ) = a := by
    rw [← key_embed,he',map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,cut]
  have e : F = MvPolynomial.C (key F) * G := by
    apply injective
    rw [he',map_mul,show embed (MvPolynomial.C (key F)) = MvPolynomial.C a by
      rw [embed,MvPolynomial.map_C]; exact congrArg MvPolynomial.C ha]
  change (key F : ZMod 2) = 0 at hs
  have hz : rho (ZMod 2) (MvPolynomial.C (key F)) = 0 := by
    rw [rho,MvPolynomial.eval₂Hom_C]
    simpa using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) hs
  rw [e,map_mul,hz,zero_mul]

end StanleyM3.HFT.IntegralTree
