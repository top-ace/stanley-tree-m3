module
public import StanleyM3.Connected.Xi

/-! The first ξ-layer of a geometric difference. Its highest t-degree
becomes the least size exponent in the corresponding boundary layer. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree HFT HFT.High
variable {x y : RTree} {l h : Multiset RTree} {F : R} {a v w d : ℕ}

structure XiLead (F : R) (v w : ℕ) : Prop where
  low : X^v ∣ xi F
  hit : (xi F).coeff v ≠ 0
  degree : ((xi F).coeff v).natDegree = w

theorem exists_XiLead (h : xi F ≠ 0) : ∃ v w, XiLead F v w := by
  classical
  have he : ∃ i : ℕ, (xi F).coeff i ≠ 0 := by
    by_contra! he
    apply h
    ext i : 2
    rw [he,coeff_zero]
  refine ⟨Nat.find he,_,X_pow_dvd_iff.mpr ?_,Nat.find_spec he,rfl⟩
  intro i hi
  by_contra hn
  exact Nat.find_min he hi hn

theorem xi_degree (F : R) (v : ℕ) :
    ((xi F).coeff v).natDegree ≤ (wt F).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_xi,layer,coeff_eq_zero_of_natDegree_lt hi,map_zero,coeff_zero]

theorem xi_one (F : R) (v : ℕ) : ((xi F).coeff v).eval 1 = (barR F).coeff v := by
  have h := Nat.lt_succ_self (wt F).natDegree
  rw [eval_eq_sum_range' ((xi_degree F v).trans_lt h)]
  conv_rhs => rw [expand h,map_sum,finsetSum_coeff]
  simp only [coeff_xi,one_pow,mul_one]

theorem bar_P (x : RTree) : barR x.P = (1+X)^(x.order-1) := by
  let _ : Invertible (1:ℚ[X]) := invertibleOne
  have h := eval₂_reflect_mul_pow barR 1 x.order (wt x.P) x.P_degree.le
  have k : eval₂ barR 1 (wt x.P) = barR x.P := by
    simpa only [map_one,wt_one] using eval₂_at_apply (p := wt x.P) barR 1
  rw [invOf_one,one_pow,mul_one,k] at h
  rw [← h,← eval_map]
  exact (barred_values x).2

theorem xi_divisible (hp : ∀ i < d, layer F i = 0) (v : ℕ) :
    X^d ∣ (xi F).coeff v := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_xi,hp i hi,map_zero,coeff_zero]

theorem XiLead.bounds (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) (hp : ∀ i < d, layer y.P i = layer x.P i) :
    d < w ∧ w < a := by
  have h0 : ((xi (y.P-x.P)).coeff v).eval 1 = 0 := by
    rw [xi_one,map_sub,bar_P,bar_P,hx,hy,sub_self,coeff_zero]
  have hv : X^d ∣ (xi (y.P-x.P)).coeff v := by
    apply xi_divisible
    intro i hi
    rw [show layer (y.P-x.P) i = layer y.P i-layer x.P i by simp [layer],hp i hi,sub_self]
  constructor
  · obtain ⟨g,hg⟩ := hv
    have hn := hl.hit
    rw [hg] at hn h0
    have hd := hl.degree
    rw [hg,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_X_pow] at hd
    rw [eval_mul,eval_pow,eval_X,one_pow,one_mul] at h0
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
    rw [he,eval_C] at h0
    exact right_ne_zero_of_mul hn (by rw [he,h0,map_zero])
  · rw [← hl.degree]
    apply (xi_degree _ _).trans_lt
    rw [map_sub]
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (y.P_degree.trans_eq hy) (x.P_degree.trans_eq hx))

theorem forest_ZLow (ht : total l = total h) (hv : X^v ∣ xi (forest l - forest h)) :
    ZLow (branchProduct l - branchProduct h) v := by
  have hf : cut (total l + 1) (forest l - forest h) = forest l - forest h := by
    have h₁ := cut_P (node l) (r := total l+1) (by simp)
    have h₂ := cut_P (node h) (r := total l+1) (by simp [ht])
    rw [P_node] at h₁ h₂
    rw [map_sub,h₁,h₂]
  intro i
  by_cases hi : i ≤ total l
  · rw [coeff_sub,branchProduct_coeff l hi,branchProduct_coeff h (hi.trans_eq ht),← ht,
      ← map_sub,show layer (forest l) (total l-i) - layer (forest h) (total l-i) =
        layer (forest l-forest h) (total l-i) by simp [layer]]
    exact geo_layer_low hf (xi_low hv _)
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega),
    coeff_eq_zero_of_natDegree_lt (by rw [branchProduct_degree]; omega),sub_zero]
  intro j _
  rw [coeff_zero]

theorem S_sub_coeff (hx : x.order = a) (hy : y.order = a) (i : ℕ) (hi : i ≤ a) :
    (S y - S x).coeff i = geo (layer (y.P-x.P) (a-i)) := by
  rw [coeff_sub,S_coeff y (by omega),S_coeff x (by omega),hx,hy,← map_sub]
  simp only [layer,map_sub,coeff_sub]

theorem S_sub_ZLow (hx : x.order = a) (hy : y.order = a)
    (hl : X^v ∣ xi (y.P-x.P)) : ZLow (S y-S x) v := by
  intro i
  by_cases hi : i ≤ a
  · rw [S_sub_coeff hx hy i hi]
    have hf : cut a (y.P-x.P) = y.P-x.P := by
      rw [map_sub,cut_P y hy.le,cut_P x hx.le]
    exact geo_layer_low hf (xi_low hl _)
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; omega),
    coeff_eq_zero_of_natDegree_lt (by rw [S_degree]; omega),sub_zero]
  intro j _
  rw [coeff_zero]

theorem xi_P_ne (hx : x.order = a) (hy : y.order = a) (h : y ≠ x) :
    xi (y.P-x.P) ≠ 0 := by
  intro e
  apply h
  apply S_injective
  rw [← sub_eq_zero]
  ext i j
  rw [coeff_zero,coeff_zero]
  exact S_sub_ZLow hx hy (v := j+1) (by rw [e]; exact dvd_zero _) i j (Nat.lt_succ_self _)

theorem XiLead.size (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) : 0 < w ∧ w < a :=
  hl.bounds hx hy (d := 0) (by simp)

theorem XiLead.S_sub (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) : ZLead (S y-S x) v (a-w) := by
  have hf : cut a (y.P-x.P) = y.P-x.P := by rw [map_sub,cut_P y hy.le,cut_P x hx.le]
  have hw := (hl.size hx hy).2
  refine ⟨S_sub_ZLow hx hy hl.low,?_,?_⟩
  · intro i hi
    rw [S_sub_coeff hx hy i (by omega)]
    exact xi_geo_zero hf hl.low _ (coeff_eq_zero_of_natDegree_lt (by rw [hl.degree]; omega))
  · rw [S_sub_coeff hx hy _ (by omega),Nat.sub_sub_self hw.le]
    apply geo_layer_hit hf (xi_low hl.low _)
    rw [← coeff_xi,← hl.degree]
    exact leadingCoeff_ne_zero.mpr hl.hit

end StanleyM3.Connected

