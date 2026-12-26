module
public import StanleyM3.Many.UnitChange

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

def partialWeight (A A' : Fin m → T) (i : Fin m) :=
  (∏ j ∈ univ.erase i,A j)*(∏ j,A' j)

theorem common_clear (A A' : Fin m → T) (i) :
    A i*partialWeight A A' i=(∏ j,A j)*(∏ j,A' j) := by
  rw [partialWeight,← mul_assoc,mul_prod_erase _ _ (mem_univ _)]

theorem Sheet.pure_row (q : Sheet d e u A A' E B B' Z J ρ) (i : Fin m)
    (h : Van (m*d) (A i-A' i)) (z : T) :
    Van (m*d+(m-1)*u) (atLine A A' E B B' i (X^0*z) 0) := by
  rw [atLine,← mul_prod_erase _ _ (mem_univ i),sub_self (E i),mul_zero,zero_mul,add_zero,add_zero]
  apply h.mul
  have hv (j) (hj : j ∈ univ.erase i) :
      Van u (A i-A' j+X^0*z*(E i-E j)+0*(B i-B' j)) := by
    have hne := (mem_erase.mp hj).1.symm
    rw [zero_mul,add_zero]
    exact ((show Van d _ from q.raw _ _).down q.wide.le).add
      (((show Van _ _ from (q.e_order i j hne).1).down (q.between i j hne).1).left _)
  have hh := Van.prod (k:=fun _ => u) hv
  rwa [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at hh

theorem Sheet.high_test (q : Sheet d e u A A' E B B' Z J ρ)
    (ha : ∀ i,(A i).coeff 0≠0) (ha' : ∀ i,(A' i).coeff 0≠0)
    (hd : ∀ i, Van (m*d) (A i-A' i))
    (h : ∀ p v : T, Van u v → ∀ i<m,Van (m*d+(m-1)*u) ((opening A A' E B B' p v).coeff i)) :
    False := by
  let U := partialWeight A A'
  let U' := partialWeight A' A
  let D := (∏ i,A i)*(∏ i,A' i)
  have hl : ∀ i, A i*U i = D := common_clear A A'
  have hr : ∀ i, A' i*U' i=D := fun i => (common_clear A' A i).trans (mul_comm ..)
  have hu (i) : (U i).coeff 0 ≠ 0 := by
    have he : D.coeff 0≠0 := by
      unfold D
      rw [← constantCoeff_apply,map_mul,constantCoeff_apply,constantCoeff_apply]
      exact mul_ne_zero (unit_product ha) (unit_product ha')
    rw [← hl i,← constantCoeff_apply,map_mul] at he
    exact right_ne_zero_of_mul he
  have hc (i j : Fin m) : Van d (U i-U j) := by
    let l : Fin m := ⟨0,by have := q.size;omega⟩
    exact common_scale hl hl ha ((show Van d _ from q.raw i l).trans
       (show Van d _ from q.raw j l).symm)
  refine q.deny hu hc (normalized_test hl hr ha ?_ ?_)
  · intro i
    apply (common_scale hl hr ha (hd i)).down
    have hp := Nat.mul_le_mul_right u (show 3≤m by have := q.size;omega)
    rw [Nat.mul_sub]
    have hm := Nat.mul_le_mul_left m q.wide.le
    omega
  intro p v hv j hj
  rw [show 2*u*(m-1)+(m*(d-u)+u)=m*d+(m-1)*u by
    rw [Nat.mul_sub m d,Nat.sub_mul,one_mul,mul_comm (2*u),Nat.sub_mul,one_mul,
      show m*(2*u)=2*(m*u) by ring]
    have hm := Nat.mul_le_mul_left m q.wide.le
    have := Nat.mul_le_mul_right u (show 1≤m by omega)
    rw [one_mul] at this
    omega]
  exact h _ _ hv j hj

end StanleyM3.Many
