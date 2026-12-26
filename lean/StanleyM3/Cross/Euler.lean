module
public import StanleyM3.Cross.Required

/-! The weight derivation is used for a homogeneous vector in the
Vandermonde kernel. It detects the first weight of every difference. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {m k j n : ℕ} {A B F G : R} {L U : Fin m → R}

def weightDiff (F : R) := (derivative (wt F)).eval 1

theorem weight_add (F G : R) : weightDiff (F+G) = weightDiff F+weightDiff G := by
  rw [weightDiff,weightDiff,weightDiff,map_add,map_add,eval_add]

theorem weight_sub (F G : R) : weightDiff (F-G) = weightDiff F-weightDiff G := by
  rw [weightDiff,weightDiff,weightDiff,map_sub,map_sub,eval_sub]

theorem weight_prod (F G : R) : weightDiff (F*G) = weightDiff F*G+F*weightDiff G := by
  rw [weightDiff,weightDiff,weightDiff,map_mul,derivative_mul,eval_add,
    eval_mul,eval_mul,wt_one,wt_one]

theorem weight_pow_rule (F : R) (j : ℕ) :
    weightDiff (F^j) = j*F^(j-1)*weightDiff F := by
  rw [weightDiff,map_pow,derivative_pow,eval_mul,eval_mul,eval_C,eval_pow,wt_one];rfl

theorem weight_sum {ι : Type} (S : Finset ι) (f : ι → R) :
    weightDiff (∑ i ∈ S,f i) = ∑ i ∈ S,weightDiff (f i) := by
  simp only [weightDiff,map_sum,eval_finsetSum]

theorem weight_value (hh : Pure n A) : weightDiff A=n*A := by
  rw [weightDiff,hh,derivative_mul,derivative_C,zero_mul,zero_add,
    derivative_X_pow,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_X,one_pow]
  ring

theorem weight_layer (F : R) (j : ℕ) : layer (weightDiff F) j=j*layer F j := by
  let n := (wt F).natDegree+1
  by_cases h : j<n
  · rw [StanleyM3.expand (show (wt F).natDegree<n from Nat.lt_succ_self _),
      weight_sum,Pairing.layer_sum,Pairing.layer_sum]
    simp_rw [weight_value (layer_pure _ _)]
    rw [sum_eq_single_of_mem j (mem_range.mpr h)]
    · rw [sum_eq_single_of_mem j (mem_range.mpr h),← nsmul_eq_mul,layer_smul]
      · simp [nsmul_eq_mul]
      exact fun i _ hi => layer_pure_zero (layer_pure ..) hi.symm
    intro i _ hi
    rw [← nsmul_eq_mul,layer_smul,layer_pure_zero (layer_pure ..) hi.symm,smul_zero]
  have hh : layer F j=0 := coeff_eq_zero_of_natDegree_lt (by dsimp [n] at h;omega)
  rw [hh,mul_zero]
  rw [StanleyM3.expand (show (wt F).natDegree<n from Nat.lt_succ_self _),weight_sum,Pairing.layer_sum]
  apply sum_eq_zero
  intro i hi
  rw [weight_value (layer_pure ..),← nsmul_eq_mul,layer_smul,
    layer_pure_zero (layer_pure ..) (by have := mem_range.mp hi;omega),smul_zero]

theorem derive_moment (hp : ∀ i,Pure k (U i)) (L : Fin m → R) (j : ℕ) :
    weightDiff (∑ i,U i*L i^(j+1)) =
      k*(∑ i,U i*L i^(j+1)) + ((j+1:ℕ):R) * ∑ i,U i * weightDiff (L i)*L i^j := by
  rw [weight_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [weight_prod,weight_value (hp i),weight_pow_rule,Nat.add_sub_cancel]
  ring

theorem weighted_orthogonal (hp : ∀ i,Pure k (U i)) (hh : ∑ i,U i*L i^(j+1)=0) :
    ∑ i,U i*weightDiff (L i)*L i^j=0 := by
  have he := derive_moment hp L j
  rw [hh,show weightDiff 0=0 by simp [weightDiff],mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))


theorem weight_agree (h : Agree n F 0) : Agree n (weightDiff F) 0 :=
  agree_zero.mpr fun i hi => by rw [weight_layer,layers_agree h hi,mul_zero]

theorem euler_order (hf : Starts k F) (hg : Starts n G)
    (he : weightDiff G * F = (weightDiff F+(j:R)*F)*G) : n = k+j := by
  have ha : Agree k (weightDiff F+(j:R)*F) 0 :=
    (weight_agree hf.1).vanish_add (hf.1.vanish_right _)
  have hh := congrArg (fun f => layer f (n+k)) he
  rw [leading_product (weight_agree hg.1) hf.1,add_comm n k,leading_product ha hg.1,
    weight_layer,Connected.layer_add,weight_layer,← nsmul_eq_mul j F,layer_smul,nsmul_eq_mul] at hh
  apply Nat.cast_injective (R:=R)
  apply mul_right_cancel₀ (mul_ne_zero hf.2 hg.2)
  rw [Nat.cast_add]
  linear_combination hh

theorem euler_ratio (hf : Starts k F) (hg : Agree k G 0)
    (he : weightDiff G * F = weightDiff F * G) :
    G * layer F k = F * layer G k := by
  let A := layer F k
  let B := layer G k
  let V := G*A-F*B
  have ha : Pure k A := layer_pure _ _
  have hb : Pure k B := layer_pure _ _
  have hz : layer V (k+k)=0 := by
    rw [show V=G*A-F*B from rfl,layer_sub,leading_product hg (Pairing.weight_pure ha).low,
      leading_product hf.1 (Pairing.weight_pure hb).low,layer_self ha,layer_self hb]
    unfold A B;ring
  apply sub_eq_zero.mp
  change V = 0
  by_contra hne
  have h₀ : weightDiff V * F = (weightDiff F+(k:R)*F)*V := by
    unfold V
    rw [weight_sub,weight_prod,weight_prod,weight_value ha,weight_value hb]
    linear_combination A*he
  have ho := euler_order hf (starts hne) h₀
  exact (starts hne).2 (by rw [ho];exact hz)

end StanleyM3.Cross
