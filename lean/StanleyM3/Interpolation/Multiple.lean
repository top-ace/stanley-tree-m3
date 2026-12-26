module
public import StanleyM3.Interpolation.Differential

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {K : Type*} [Field K] {a b₀ : K}
variable {P Q U V D E : K[X]} {x : Fin m → K}

theorem derivative_factor (U : K[X]) (a : K) (l : ℕ) :
    ∃ D : K[X], derivative ((X-C a)^(l+1)*U) = (X-C a)^l*D ∧
      D.eval a = (l+1:K)*U.eval a := by
  refine ⟨C (l+1:K)*U + (X-C a)*derivative U,?_,?_⟩
  · rw [derivative_mul,derivative_pow_succ,derivative_X_sub_C];ring
  rw [eval_add,eval_mul,eval_C,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]

theorem simple_factor (ha : Q.eval a=0) (hb : Q.eval b₀=0) (hne : b₀≠a)
    (hn : Q ≠ 0) (hd : Q.natDegree ≤ 2) :
    ∃ V : K[X], Q=(X-C a)*V ∧ V.eval a ≠ 0 := by
  obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot a from ha)
  refine ⟨V,hV,fun h => ?_⟩
  obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr (show V.IsRoot a from h)
  rw [hV,hU,← mul_assoc,← pow_two] at hn hd hb
  have hu : U ≠ 0 := right_ne_zero_of_mul hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) hu,natDegree_pow,natDegree_X_sub_C] at hd
  have he := eq_C_of_natDegree_eq_zero (show U.natDegree=0 by omega)
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C,he,eval_C] at hb
  rw [he,(mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne)),map_zero] at hu
  exact hu rfl


theorem first_local (hp : P=(X-C a)^(l+2)*U) (hq : Q=(X-C a)*V)
    (hd : derivative P=(X-C a)^(l+1)*D) (he : derivative (derivative P)=(X-C a)^l*E)
    (hr : P^2 ∣ residual P Q) :
    (U*(derivative Q*D+2*V*E)-V*D^2).eval a = 0 := by
  obtain ⟨T,ht⟩ := hr
  have hh : U*(derivative Q*D+2*V*E)-V*D^2=(X-C a)*(U^2*T) := by
    apply mul_left_cancel₀ (pow_ne_zero (l+l+3) (X_sub_C_ne_zero a))
    rw [residual,transport,he,hd,hp,hq] at ht
    rw [hq]
    linear_combination ht
  rw [hh,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]

theorem multiple_contradiction [CharZero K] (hp : P=(X-C a)^(l+2)*U)
    (hu : U.eval a ≠ 0) (hq : Q=(X-C a)*V) (hv : V.eval a ≠ 0)
    (hr : P^2 ∣ residual P Q) : False := by
  obtain ⟨D,hd,hd'⟩ := derivative_factor U a (l+1)
  rw [← hp] at hd
  obtain ⟨E,he,he'⟩ := derivative_factor D a l
  rw [← hd] at he
  have hh := first_local hp hq hd he hr
  have hn : (derivative Q).eval a=V.eval a := by
    rw [hq,derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,
      eval_X,eval_C,sub_self,zero_mul,add_zero]
  simp only [eval_sub,eval_mul,eval_pow,eval_add,eval_ofNat,hn,he',hd',Nat.cast_add,
    Nat.cast_one] at hh
  have ht : (l+2:K)*(l+1:K)*U.eval a^2*V.eval a=0 := by linear_combination hh
  have h₁ : (l+1:K)≠0 := by exact_mod_cast (by omega : l+1≠0)
  have h₂ : (l+2:K)≠0 := by exact_mod_cast (by omega : l+2≠0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₁) (pow_ne_zero _ hu)) hv ht


theorem repeated_node (hij : i ≠ j) (he : x i=x j) :
    ∃ (l : ℕ) (U : K[X]), nodes x = (X-C (x i))^(l+2)*U ∧ U.eval (x i) ≠ 0 := by
  have hp := (nodes_monic x).ne_zero
  have hn : nodes x=(X-C (x i))^2*skipTwo x i j := by
    rw [nodes_split x i,except_split x (mem_erase.mpr ⟨hij.symm,mem_univ j⟩ :
      j ∈ univ.erase i),← he,pow_two,mul_assoc]
  rw [hn] at hp
  obtain ⟨U,hU,hu⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    (right_ne_zero_of_mul hp) (x i)
  exact ⟨_,U,by rw [hn,hU,add_comm _ 2,pow_add,mul_assoc],mt dvd_iff_isRoot.mpr hu⟩

theorem no_quadratic [CharZero K] (hm : 4≤m) (hv : ∃ i j, x i ≠ x j)
    (hQ : Q.natDegree≤2) (he : ∀ i,Q.eval (x i)=0)
    (hr : (nodes x)^2 ∣ residual (nodes x) Q) : Q=0 := by
  by_contra hn
  have hh : ¬Function.Injective x := by
    intro hx
    have hd := natDegree_le_of_dvd (nodes_dvd hx he) hn
    rw [nodes_degree] at hd;omega
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨i,j,hij,hne⟩ := hh
  obtain ⟨l,U,hp,hu⟩ := repeated_node hne hij
  obtain ⟨r,s,hrs⟩ := hv
  have hk : ∃ k, x k ≠ x i := by
    by_cases h : x r=x i
    · exact ⟨s,fun he => hrs (h.trans he.symm)⟩
    exact ⟨r,h⟩
  obtain ⟨k,hk⟩ := hk
  obtain ⟨V,hq,hv⟩ := simple_factor (he i) (he k) hk hn hQ
  exact multiple_contradiction hp hu hq hv hr

end StanleyM3.Interpolation
