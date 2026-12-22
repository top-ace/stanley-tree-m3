module
public import StanleyM3.HFT.ChildDegrees
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

theorem relation_degree (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q)
    (hw : Place.Base K w) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (ht : w (t-a*y^q) < w y^q)
    (f : ℕ → E) (hf : ∀ b, 1 ≤ b → b ≤ j → w (f b) < w y^(q*b))
    {P : E[X]} (h0 : P.coeff 0 = 0) (hne : P ≠ 0) (hd : P.natDegree ≤ j)
    (hwidth : Width K (y^p) k P)
    (he : ∑ b ∈ Finset.Ico 1 (j+1), P.coeff b * (t^b+f b) = 0) :
    (minpoly K ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  classical
  choose F hdF hF using hwidth
  let S := Finset.range (k+1) ×ˢ Finset.Ico 1 (j+1)
  let c := fun i : ℕ × ℕ => (F i.2).coeff i.1
  let s := S.filter (fun i => c i ≠ 0)
  have eq (b : ℕ) : ∑ i ∈ Finset.range (k+1),
      algebraMap K E ((F b).coeff i)*(y^p)^i = P.coeff b := by
    rw [← hF b,aeval_eq_sum_range' (Nat.lt_succ_of_le (hdF b))]
    simp only [Algebra.smul_def]
  have hs : s.Nonempty := by
    by_contra hem
    have hl : 0 < P.natDegree := by
      by_contra! h
      exact hne (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),h0,map_zero])
    apply leadingCoeff_ne_zero.mpr hne
    rw [leadingCoeff,← eq]
    apply Finset.sum_eq_zero
    intro i hi
    have : c (i,P.natDegree) = 0 := by
      by_contra bad
      exact hem ⟨(i,P.natDegree),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hi,Finset.mem_Ico.mpr ⟨hl,Nat.lt_succ_of_le hd⟩⟩,bad⟩⟩
    change (F P.natDegree).coeff i = 0 at this
    rw [this,map_zero,zero_mul]
  refine weighted_degree (c := c) hp hq hco hs ?_
    (fun _ hi => (Finset.mem_filter.mp hi).2) hw hy ha ha' ht f hf ?_
  · intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h₁),(Finset.mem_Ico.mp h₂).1,
      Nat.le_of_lt_succ (Finset.mem_Ico.mp h₂).2⟩
  rw [Finset.sum_subset (show s ⊆ S from Finset.filter_subset ..) ?_]
  · rw [Finset.sum_product,Finset.sum_comm]
    simp only [c,← Finset.sum_mul,eq]
    exact he
  intro i hi hn
  have : c i = 0 := by
    by_contra hc
    exact hn (Finset.mem_filter.mpr ⟨hi,hc⟩)
  rw [this,map_zero,zero_mul,zero_mul]
open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

omit [CharZero E] in
theorem difference_relation (ho : X₀.order = r) (ho' : X₁.order = r) (hj : j ≤ r)
    (h₀ : (X₀.D.map π).IsRoot t) (h₁ : (X₁.D.map π).IsRoot t)
    {P : E[X]} (e : P = X₀.L.map π - X₁.L.map π) (h0 : P.coeff 0 = 0) (hd : P.natDegree ≤ j) :
    ∑ b ∈ Finset.Ico 1 (j+1), P.coeff b * (t^b+π (StanleyM3.p b)) = 0 := by
  let c := π X₀.U - π X₁.U
  have ef : P + C c = X₀.D.map π - X₁.D.map π := by
    rw [e,D_eq,D_eq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_add,Polynomial.map_C]
    unfold c
    rw [map_sub]
    ring
  have hd' : (P+C c).natDegree ≤ j := by rwa [natDegree_add_C]
  have hl : Eliminate.L j (π ∘ StanleyM3.p) (P+C c) = 0 := by
    rw [Eliminate.L_cut hd',← Eliminate.L_cut (hd'.trans hj),ef,Eliminate.L_sub,
      Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]
  rw [Eliminate.L_add,Eliminate.L_C,Eliminate.L,h0,sub_zero,add_neg_eq_zero] at hl
  have he : (P+C c).eval t = 0 := by
    rw [ef,eval_sub,IsRoot.def.mp h₀,IsRoot.def.mp h₁,sub_self]
  rw [eval_add,eval_C,eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),h0,zero_mul,zero_add,← hl] at he
  simp only [mul_add,Finset.sum_add_distrib]
  simpa only [Function.comp_apply,mul_comm] using he

variable [IsAlgClosed E]

theorem upper_of_partner (d : Data π r j l m) (hx : X₀ ∈ l+m)
    (hmax : ∀ x ∈ l+m, x.order = r ∧ count j x.children = k)
    (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q) (hs : p < q*j)
    (hw : Place.Base (lower π (j-1)) w) (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    (ht : w (t-a*y^q) < w y^q) (h₀ : (X₀.D.map π).IsRoot t) :
    (minpoly (lower π (j-1)) ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  obtain ⟨X₁,hx',hne,h₁⟩ := root_partner d hx h₀
  obtain ⟨ho,hk⟩ := hmax _ hx
  obtain ⟨ho',hk'⟩ := hmax _ hx'
  have hsh := short_of_max d.toSizes hx ho le_rfl
  have hsh' := short_of_max d.toSizes hx' ho' le_rfl
  let P := X₀.L.map π - X₁.L.map π
  have h0 : P.coeff 0 = 0 := by simp [P,core_zero]
  have hne' : P ≠ 0 := fun h => hne (core_inj (ho.trans ho'.symm)
    (low_equal d.ind d.lt (low_core hsh) (low_core hsh') (sub_eq_zero.mp h)))
  have hd : P.natDegree ≤ j := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
    unfold P
    rw [coeff_sub,coeff_map,coeff_map,common d _ hx' ho' _ hx ho b hb,sub_self]
  have hwidth := (width_core π hsh hk).sub (width_core π hsh' hk')
  rw [hu] at hwidth
  refine relation_degree hp hq hco hw hy ha ha' ht (π ∘ StanleyM3.p) ?_ h0 hne' hd hwidth
    (difference_relation ho ho' d.lt.le h₀ h₁ rfl h0 hd)
  intro b hb hb'
  rcases hb'.eq_or_lt with rfl|h
  · rw [Function.comp_apply,hu,map_pow]
    exact pow_lt_pow_right₀ hy hs
  exact (hw ⟨_,Eliminate.lower_p π hb (by omega : b ≤ j-1)⟩).trans_lt
    (one_lt_pow₀ hy (Nat.mul_pos hq hb).ne')

end StanleyM3.HFT.WeightFace
