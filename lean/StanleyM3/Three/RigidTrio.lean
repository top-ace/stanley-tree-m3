module
public import StanleyM3.Three.FixedRow

/-! Two consequences of the integral profile theorem. A constant
row of three nonzero coefficients summing to zero cannot annihilate
three distinct profiles. Neither can it generate the differences
of three distinct pairs at all weights. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}
variable {X₀ Y₀ : Trio RTree} {d₀ : Trio R}

def omission (x : RTree) := wt x.P
def rawGap (X₀ Y₀ : Trio RTree) (i : Fin 3) := omission (X₀ i)-omission (Y₀ i)

theorem omission_inj (ho : x.order=y.order) (he : omission x=omission y) : x=y := by
  apply geometric_prefix ho
  intro i _
  rw [layer,map_sub]
  unfold omission at he
  rw [he,sub_self,coeff_zero,map_zero]

theorem layer_eq (x : RTree) (i : ℕ) : (omission x).coeff i = layer x.P i := rfl

theorem minor_eq {a b : R} {A B : R[X]} (ha : a ≠ 0) (he : C a*B=C b*A) (i j : ℕ) :
    A.coeff i * B.coeff j=A.coeff j * B.coeff i := by
  have hh (i) : a*B.coeff i=b*A.coeff i := by
    rw [← coeff_C_mul,he,coeff_C_mul]
  apply mul_left_cancel₀ ha
  linear_combination A.coeff i * hh j - A.coeff j * hh i

theorem no_gap (hX : ∀ i, (X₀ i).order=d) (hY : ∀ i, (Y₀ i).order=d)
    (hd : ∀ i, d₀ i ≠ 0) (hu : ∑ i, d₀ i=0)
    (he : ∀ i, C (d₀ 0)*rawGap X₀ Y₀ i=C (d₀ i)*rawGap X₀ Y₀ 0) :
    ∀ i, X₀ i=Y₀ i := by
  have hz : ∑ i, rawGap X₀ Y₀ i=0 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (hd 0))
    rw [mul_sum,mul_zero,sum_congr rfl (fun i _ => he i),← sum_mul,← map_sum,hu,map_zero,zero_mul]
  by_cases h : rawGap X₀ Y₀ 0=0
  · intro i
    apply omission_inj ((hX i).trans (hY i).symm)
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((he i).trans (by rw [h,mul_zero]))).resolve_left (C_ne_zero.mpr (hd 0))
  have hn (i) : X₀ i ≠ Y₀ i := by
    intro hxy
    have he' := he i
    rw [show rawGap X₀ Y₀ i=0 from by rw [rawGap,hxy,sub_self],mul_zero] at he'
    exact mul_ne_zero (C_ne_zero.mpr (hd i)) h he'.symm
  exfalso
  apply no_collinear_pairs (hn 0) (hn 1) (hn 2) (hX _) (hX _) (hX _) (hY _) (hY _) (hY _)
  · intro i _
    have hh := congrArg (fun f : R[X] => f.coeff i) hz
    simpa only [Fin.sum_univ_three,coeff_add,rawGap,coeff_sub,layer_eq,coeff_zero] using hh
  intro i _ j _
  simpa only [rawGap,coeff_sub,layer_eq] using minor_eq (hd _) (he 1) i j

theorem no_triple (hX : ∀ i, (X₀ i).order=d)
    (hd : ∀ i, d₀ i ≠ 0) (hu : ∑ i, d₀ i=0)
    (he : ∑ i, omission (X₀ i)*C (d₀ i)=0) :
    ∀ i, X₀ i=X₀ 0 := by
  let F := omission ∘ X₀
  have hf (i j) : F i=F j → X₀ i=X₀ j := omission_inj ((hX i).trans (hX j).symm)
  have hh (i : Fin 3) : ∑ j, (F j-F i)*C (d₀ j)=0 := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,← map_sum,hu,map_zero,mul_zero,sub_zero]
    exact he
  have h₁ := hh 0
  rw [Fin.sum_univ_three,sub_self,zero_mul,zero_add] at h₁
  by_cases h : X₀ 1=X₀ 0
  · have h' : F 1=F 0 := congrArg omission h
    rw [h',sub_self,zero_mul,zero_add] at h₁
    have hh' := hf 2 0 (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (C_ne_zero.mpr (hd 2))))
    intro i;fin_cases i <;> simp_all
  have hv : F 1-F 0 ≠ 0 := sub_ne_zero.mpr (mt (hf _ _) h)
  have hn : X₀ 2 ≠ X₀ 0 := by
    intro he'
    rw [show F 2=F 0 from congrArg omission he',sub_self,zero_mul,add_zero] at h₁
    exact mul_ne_zero hv (C_ne_zero.mpr (hd _)) h₁
  have h₂ : X₀ 2 ≠ X₀ 1 := by
    intro he'
    have hz := hh 1
    rw [Fin.sum_univ_three,show F 2=F 1 from congrArg omission he',sub_self,zero_mul,add_zero,
      zero_mul,add_zero] at hz
    exact mul_ne_zero (sub_ne_zero.mpr (mt (hf _ _) (Ne.symm h))) (C_ne_zero.mpr (hd _)) hz
  exfalso
  obtain ⟨i,j,hij⟩ := HFT.Profiles.nonzero_minor false (Ne.symm h) (Ne.symm hn) (Ne.symm h₂)
    ((hX _).trans (hX _).symm) ((hX _).trans (hX _).symm)
  have hm : C (d₀ 2)*(F 2-F 0) = C (-d₀ 1)*(F 1-F 0) := by
    rw [map_neg];linear_combination h₁
  have hx := minor_eq (hd 2) hm i.val j.val
  apply hij
  apply HFT.IntegralTree.injective
  simp only [map_mul,map_sub,HFT.Profiles.embed_entries,Bool.false_eq_true,ite_false]
  conv_rhs => rw [mul_comm]
  simpa only [F,Function.comp_apply,coeff_sub,layer_eq] using hx

end StanleyM3.Three
