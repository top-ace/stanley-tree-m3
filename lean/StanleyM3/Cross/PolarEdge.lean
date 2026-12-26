module
public import StanleyM3.Cross.Polar

/-! The second edge coefficient computed by polarization. -/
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


theorem norm1_sub (S : Finset (Fin m)) (E X Y : Fin m → R) :
    norm1 S E X - norm1 S E Y = norm1 S E (X-Y) := by
  simp [norm1,sub_mul,sum_sub_distrib]

include q

theorem Edge.scale_norm (ht : t ≠ b) (hj : 2*(H-g)<j) (i : Fin m) :
    Agree (H+(w-(g+g))+1)
      (L a k x b t*(norm2 (univ.erase i) (L a k x b) (V a j x b) -
        norm2 (univ.erase i) (L a k x b) (V' a j x y b)))
      (2*V a j x b t*(m-2:ℕ)*(norm1 (univ.erase i) (L a k x b) (V a j x b) -
        norm1 (univ.erase i) (L a k x b) (V' a j x y b))) := by
  have hu (i : Fin m) : Agree j ((V a j x b-V' a j x y b) i) 0 := by
    rw [Pi.sub_apply,V,V',sub_sub_sub_cancel_right]
    exact agree_sub.mpr (q.precise_aux i)
  have hv (i : Fin m) : Agree (min (3*H-g) (j+H))
      (L a k x b t*((V a j x b+V' a j x y b) i)) (2*V a j x b t*L a k x b i) := by
    rw [Pi.add_apply,mul_comm (L a k x b t),add_mul]
    convert (q.V_ratio ht i).add (q.V'_ratio ht i) using 1
    ring
  have hh := polar_compare (fun i => (q.V_traces i b).1) hu hv (univ.erase i)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,show m-1-2=m-3 by omega,
    show m-1-1=m-2 by omega] at hh
  rw [polar_sub,norm1_sub]
  have hp := q.advance
  have hr := q.reduce
  have hw := q.formula
  have hm := q.three
  have he : (m-3)*H+2*H=(m-1)*H := by
    rw [← Nat.right_distrib,show m-3+2=m-1 by omega]
  exact hh.mono (by omega)

theorem Edge.polar (ht : t ≠ b) (hj : 2*(H-g)<j) :
    Agree (H+(w-(g+g))+1)
      (L a k x b t*jetTop2 a k j x b (core l h))
      (2*V a j x b t*jetTop1 a k j x b (core l h)) := by
  have he := agree_sum (s:=univ) (fun i _ => q.scale_norm ht hj i)
  rw [← mul_sum,← mul_sum] at he
  have hh := he.mul (Agree.refl _ ((m-3).factorial:R))
  have hm := q.three
  have hf : (m-2).factorial=(m-2)*(m-3).factorial := by
    rw [show m-2=m-3+1 by omega,Nat.factorial_succ]
  rw [q.product_one,q.product_two,hf,Nat.cast_mul]
  convert hh using 1 <;> ring

theorem Edge.limiting (ht : t ≠ b) (hj : 2*(H-g)<j) :
    fixedR a k H x b t * layer (jetTop2 a k j x b (core l h)) (w-(g+g)) =
      2*fixedS a j H g x b t * layer (jetTop1 a k j x b (core l h)) (w-g) := by
  have hh := q.polar ht hj _ (Nat.lt_succ_self _)
  have hg := q.reduce
  have hw := q.twog
  rw [leading_product (q.V_traces t b).1 (q.extract2 ht).1,
    mul_assoc,two_mul,Connected.layer_add,show H+(w-(g+g))=H-g+(w-g) by omega,
    leading_product (q.V_traces t b).2.1 (q.extract1 ht).1] at hh
  rw [mul_assoc,two_mul]
  exact hh


theorem Edge.impossible (hj : 2*(H-g)<j) : False := by
  obtain ⟨t,b,ht,_⟩ := q.achieved
  have he := q.limiting ht hj
  have h₁ := (q.extract1 ht).2
  have h₂ := (q.extract2 ht).2
  have hm := q.three
  have hf : (m-2).factorial=(m-2)*(m-3).factorial := by
    rw [show m-2=m-3+1 by omega,Nat.factorial_succ]
  rw [D1,hf,Nat.cast_mul] at h₁
  rw [D2] at h₂
  have hn : ((m-1:ℕ):R)*((m-2:ℕ):R)*fixedS a j H g x b t^2*rowLead k x y b*
      ((m-3).factorial:R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 (q.fixedS_ne ht)))
        (lead_ne q.toMixed q.paired b)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply hn
  linear_combination fixedR a k H x b t*he + 2*fixedS a j H g x b t*h₁ - h₂

end StanleyM3.Cross
