module
public import StanleyM3.Cross.Edge

/-! At the boundary all the original contacts coincide. The Euler
variation has leading ratio equal to the contact itself. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)

theorem Dual.euler {U L : Fin m → R} (h : Dual n L U) (hu : ∀ i,Pure j (U i)) :
    Dual n L (fun i => U i*weightDiff (L i)) := by
  intro t
  have hh := weight_agree (h (t+1))
  rw [derive_moment hu,← nsmul_eq_mul (t+1)] at hh
  have h₀ := hh.sub ((h (t+1)).vanish_right (j:R))
  rw [add_sub_cancel_left,sub_zero] at h₀
  apply Agree.cancel_smul (Nat.succ_ne_zero t)
  rwa [smul_zero]

theorem Dual.omit_two {L U : Fin m → R} {p r : ℕ} (h : Dual n L U)
    (hb : U b=0) (ht : U t=0) (hi : i ≠ b) (hi' : i ≠ t) (htb : t ≠ b)
    (hv : Starts p (L i-L b)) (hv' : Starts r (L i-L t)) :
    Agree (n+p+r) (U i*nodal L i) 0 := by
  have hh := ((h.project (i:=i) hb ht).vanish_mul hv'.1).vanish_mul hv.1
  rw [nodal,← prod_erase_mul _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← prod_erase_mul _ _ (mem_erase.mpr ⟨htb,mem_erase.mpr
      ⟨hi'.symm,mem_univ _⟩⟩ : t ∈ (univ.erase i).erase b),
    ← mul_assoc,← mul_assoc,add_right_comm]
  exact hh

theorem weight_lead (hh : Starts n F) :
    Pairing.WeightAt (weightDiff F) n (n*layer F n) :=
  ⟨weight_agree hh.1,weight_layer ..⟩

include q

theorem Edge.normal (i : Fin m) :
    Starts w (shiftDelta a j x y i * nodal (top a k x) i) := by
  have hh := finset_starts (univ.erase i) (f:=fun t => top a k x i-top a k x t)
    (d:=heights k x i) (fun t ht => q.top_contact (mem_erase.mp ht).1.symm)
  rw [← q.weights i,← show j=rho (x i) (y i) from q.equal_order i]
  exact (q.at_touch (q.equal_order i)).mul hh

theorem Edge.euler_minor (ht : t ≠ b) (hi : i ≠ b) (hi' : i ≠ t) :
    Agree (heights k x i b+heights k x t b+1)
      (triangle (top a k x) (weightDiff ∘ top a k x) b t i) 0 := by
  let L := top a k x
  let F := weightDiff ∘ L
  have ha := agree_sub.mp (q.top_contact ht).1
  have he : Agree (heights k x t b-0) (F t) (F b) := by
    unfold F L
    rw [Function.comp_apply,Function.comp_apply,← agree_sub,← weight_sub]
    exact weight_agree (q.top_contact ht).1
  have hh := q.derivative.triangle (e:=0) (V:=F) (q.derivative.euler q.shift_pure) ha he
  have h₁ := hh.omit_two (b:=b) (t:=t)
    (by rw [(triangle_zero ..).1,mul_zero]) (by rw [(triangle_zero ..).2,mul_zero])
    hi hi' ht (q.top_contact hi) (q.top_contact hi')
  have h₂ := q.reduce.trans_le (q.between hi').1
  apply cancel_weight (q.normal i)
  rw [← mul_assoc,mul_comm _ (shiftDelta a j x y i)]
  exact h₁.mono (by omega)

theorem Edge.one_row (ht : t ≠ b) (hi : i ≠ b) :
    heights k x i b=heights k x t b := by
  by_cases hi' : i=t
  · rw [hi']
  have hh := q.euler_minor ht hi hi'
  have hs := q.top_contact hi
  have hr := q.top_contact ht
  have he := agree_sub.mp hh _ (Nat.lt_succ_self _)
  simp only [Function.comp_apply,← weight_sub] at he
  rw [leading_product (weight_agree hs.1) hr.1,add_comm,
    leading_product (weight_agree hr.1) hs.1,weight_layer,weight_layer] at he
  apply Nat.cast_injective (R:=R)
  apply mul_right_cancel₀ (mul_ne_zero hs.2 hr.2)
  linear_combination he

theorem Edge.common_height (hi : i ≠ b) : heights k x i b=H := by
  obtain ⟨u,v,hu,hv⟩ := q.achieved
  by_cases h : u=b
  · subst u
    rw [q.one_row hu.symm hi,heights_symm,heights,← hv]
  rw [q.one_row h hi,heights_symm,q.one_row hu.symm (Ne.symm h),heights_symm,heights,← hv]

theorem Edge.formula : w=j+(m-1)*H := by
  obtain ⟨i,hi⟩ := q.touch
  rw [← q.weights i,← show j=rho (x i) (y i) from hi,rowSum]
  change j + ∑ t ∈ univ.erase i,heights k x i t = _
  rw [sum_congr rfl (g:=fun _ => H) (fun t ht => q.common_height (mem_erase.mp ht).1.symm)]
  simp

theorem Edge.top_start (hi : i ≠ b) : Starts H (top a k x i-top a k x b) := by
  rw [← q.common_height hi];exact q.top_contact hi

theorem Edge.next_start (hi : i ≠ b) :
    Starts (H-g) (slope (a-j) (x i)-slope (a-j) (x b)) := by
  rw [← q.common_height hi];exact q.contact _ _ hi

end StanleyM3.Cross
