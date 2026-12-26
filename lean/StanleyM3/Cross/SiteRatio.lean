module
public import StanleyM3.Cross.Site

/-! At the new free position only the slope gaps contribute off the diagonal. -/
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

variable {g : ℕ} {t : Fin m} {z : RTree}
variable (q : Site a m s c k w H j g l h u v x y)

def principalProduct (a j : ℕ) (x y : Fin m → RTree) (b : Fin m) :=
  deltaQ x y b * ∏ i ∈ univ.erase b,L a j x b i

include q

theorem Site.off (b i : Fin m) (hn : n<k) :
    (line a j (y i)-line a j (x b)).coeff n=p (a-j)*layer (L a j x b i) n := by
  have hl : n<a-j := by have := q.short;have := q.later;omega
  rw [line_eq (q.left_order b) q.j_pos q.short,line_eq (q.right_order i) q.j_pos q.short,
    coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,← q.matched,L,layer_sub]
  change layer _ _ + _ - (layer _ _ + _) = _
  rw [body_low (q.right_order i) hl,body_low (q.left_order b) hl,
    show layer (y i).P n = layer (x b).P n from q.failure.prefix n hn _ (q.right_mem i)
      _ (q.left_mem b)]
  simp [layer,mul_sub,top]

theorem Site.neg_leg (b : Fin m) :
    -(line a j (y b)-line a j (x b))=wt (deltaQ x y b) := by
  rw [with_C q.j_pos q.short (q.left_order b) (q.right_order b),q.matched,
    sub_self,map_zero,mul_zero,add_zero,← map_neg,neg_sub,tailQ,tailQ,q.left_order,
    q.right_order,sub_sub_sub_cancel_right]
  rfl

theorem Site.leg_at (hi : i ≠ b) :
    At (line a j (y i)-line a j (x b)) (heights k x b i-g)
      (p (a-j)*layer (L a j x b i) (heights k x b i-g)) := by
  have hv := (Nat.sub_le (heights k x b i) g).trans_lt (q.between hi.symm).2
  refine ⟨X_pow_dvd_iff.mpr ?_,q.off b i hv⟩
  intro n hn
  have he : Agree (heights k x b i-g) (L a j x b i) 0 := by
    rw [heights_symm]
    exact (q.contacts i b hi).1
  rw [q.off b i (hn.trans hv),layers_agree he hn,mul_zero]

theorem Site.base_start (b : Fin m) :
    Starts (fee m w g) (principalProduct a j x y b) := by
  rw [← q.weights b]
  exact (q.diagonal b).mul (finset_starts (univ.erase b) (d:=fun i => heights k x b i-g) (f:=L a j x b) (fun i hi => by
    rw [heights_symm]
    exact q.contacts i b (mem_erase.mp hi).1))

theorem Site.base_pd (b : Fin m) :
    pderiv (a-j) (principalProduct a j x y b)=0 := by
  have ha : a<2*(a-j) := by have := q.short;omega
  rw [principalProduct,pderiv_mul,deltaQ,map_sub,
    show pderiv (a-j) (x b).Q=pderiv (a-j) (y b).Q from q.matched b,sub_self,
    zero_mul,zero_add,pd_finset _ (fun i _ => ?_),mul_zero]
  rw [L,top,top,map_sub,slope_const (q.left_order i) ha,slope_const (q.left_order b) ha,sub_zero]

theorem Site.leg_product (b : Fin m) :
    At (-cross (line a j) h (x b)) (fee m w g)
      (p (a-j)^(m-1)*layer (principalProduct a j x y b) (fee m w g)) := by
  rw [q.paired.cross_prod,← mul_prod_erase _ _ (mem_univ b),show ∀ P Q : R[X], -(P*Q)= -P*Q from fun _ _ => by ring,q.neg_leg]
  have he := at_finset (univ.erase b) (d:=fun i => heights k x b i-g)
    (f:=fun i => line a j (y i)-line a j (x b)) (fun i hi => q.leg_at (mem_erase.mp hi).1)
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin] at he
  have he' := at_finset (univ.erase b) (d:=fun i => heights k x b i-g)
    (f:=fun i => wt (L a j x b i))
    (g:=fun i => layer (L a j x b i) (heights k x b i-g)) (fun i hi => by
      rw [heights_symm]
      exact ⟨by simpa only [sub_zero,L,top] using agree_iff.mp (q.contacts i b (mem_erase.mp hi).1).1,rfl⟩)
  have h₀ : At (wt (deltaQ x y b)) (orders x y b) (layer (deltaQ x y b) (orders x y b)) :=
    ⟨by simpa only [sub_zero] using agree_iff.mp (q.diagonal b).1,rfl⟩
  have hh := (h₀.mul he').coeff
  rw [← q.weights b,principalProduct,layer,map_mul,map_prod,hh,mul_left_comm (p _^_)]
  exact h₀.mul he

end StanleyM3.Cross
