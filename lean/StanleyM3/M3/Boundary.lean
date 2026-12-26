module
public import StanleyM3.M3.Regular

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_pow)

theorem root_boundary {f : R[X]} (hm : 0 < m) (hd : f.natDegree ≤ m)
    (ht : pderiv r (f.coeff m) = 0)
    (hf : ∀ i < m, Agree n (f.coeff i) 0)
    (hg : ∀ i < m-1, Agree n (pderiv r (f.coeff i)) 0) (A : R) :
    Agree n (pderiv r (f.eval A))
      ((pderiv r (f.coeff (m-1)) + f.coeff m * (m • pderiv r A)) * A^(m-1)) := by
  have e : Agree n (pderiv r (∑ i ∈ Finset.range (m-1), f.coeff i*A^i)) 0 := by
    rw [map_sum]
    apply agree_sum_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [pderiv_mul]
    exact ((hg _ this).vanish_left _).vanish_add ((hf _ (by omega)).vanish_left _)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_range_succ]
  have hv : ∑ i ∈ Finset.range m, f.coeff i*A^i =
      (∑ i ∈ Finset.range (m-1), f.coeff i*A^i)+f.coeff (m-1)*A^(m-1) := by
    rw [← Finset.sum_range_succ,Nat.sub_add_cancel hm]
  rw [hv,map_add,map_add,pderiv_mul,pderiv_mul,ht,zero_mul,zero_add,pderiv_pow (n:=m)]
  have h₁ := (hf (m-1) (by omega)).vanish_left (pderiv r (A^(m-1)))
  have he : (pderiv r (f.coeff (m-1)) + f.coeff m * (m • pderiv r A)) * A^(m-1) =
      0+(pderiv r (f.coeff (m-1))*A^(m-1)+0)+f.coeff m*(m*A^(m-1)*pderiv r A) := by
    rw [nsmul_eq_mul];ring
  rw [he]
  exact (e.add ((Agree.refl _ _).add h₁)).add (Agree.refl _ _)

theorem tail_sum_deriv (hr : r < a) (hl : ∀ x ∈ l, x.order = a) :
    pderiv r (l.map tailQ).sum = sel (slope r) l 1 := by
  rw [sel_one,map_multiset_sum,Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl (fun x hx => slope_tail (hl x hx) hr)

theorem Agree.summed {f g : RTree → R} (h : ∀ x ∈ l, Agree n (f x) (g x)) :
    Agree n (l.map f).sum (l.map g).sum := by
  induction l using Multiset.induction_on with
  | empty => exact Agree.refl _ _
  | cons x l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h x (by simp)).add (ih fun z hz => h z (by simp [hz]))

variable (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
  (hr : r < a) (hc : Clear r u v) (he : u ≠ v) (hg : Regular r l h)
include q hp hr hc he hg
theorem Prepared.boundary (hx : x ∈ l) :
    Agree (gap l h u v + 1) (pderiv r (h.map fun y => tailQ y-tailQ x).prod) 0 := by
  have hz₁ := Connected.pderiv_forest (s:=u) fun z hz => hc z (by simp [hz])
  have hz₂ := Connected.pderiv_forest (s:=v) fun z hz => hc z (by simp [hz])
  have ht : pderiv r (col a l h u v m) = 0 := by rw [q.col_top,map_sub,hz₁,hz₂,sub_self]
  have hs := (q.gap_small he).1
  have hlow (j : ℕ) (hj : j < m) : Agree (gap l h u v+1) (col a l h u v j) 0 := by
    have h₁ := Nat.mul_le_mul_left a (show j ≤ m-1 by omega)
    rw [mul_comm a (m-1)] at h₁
    exact (q.col_low j).mono (by omega)
  have hlow' (j : ℕ) (hj : j < m-1) : Agree (gap l h u v+1) (pderiv r (col a l h u v j)) 0 :=
    (q.col_deriv hj hr.le).mono (by omega)
  have hv := root_boundary (by have := q.three;omega : 0 < m) q.degree ht hlow hlow' (-tailQ x)
  change Agree _ (pderiv r _) ((pderiv r (col a l h u v (m-1)) +
    col a l h u v m * (m • pderiv r (-tailQ x))) * _) at hv
  rw [mark_eval,delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,map_mul,
    (HFT.forest_low q.smallR).subst_eq,other_product q.right,map_neg,pderiv_mul,
    hz₂,mul_zero,add_zero,q.col_top,q.col_second,map_sub,pderiv_mul,pderiv_mul,
    hz₁,hz₂,mul_zero,mul_zero,add_zero,add_zero,tail_sum_deriv hr q.left,
    tail_sum_deriv hr q.right,← hp.first_sym q hr hc,← mul_sub,map_neg,slope_tail (q.left x hx) hr,
    mul_comm (sel _ _ _),← mul_add] at hv
  have hzero : Agree 1 (sel (slope r) l 1 + m • -slope r x) 0 := by
    have hh : Agree 1 (l.map (slope r)).sum (l.map fun _ => slope r x).sum :=
      Agree.summed fun z hz i hi => by
        rw [show i=0 by omega]
        exact hg.constant hr q hp z (by simp [hz]) x (by simp [hx])
    rw [Multiset.map_const',Multiset.sum_replicate,q.lenL] at hh
    rw [sel_one,smul_neg,← sub_eq_add_neg,agree_sub]
    exact hh
  have hh := (hv.trans (((q.gap_small he).2.1.vanish_mul hzero).vanish_left _)).vanish_neg
  rw [neg_neg] at hh
  exact Agree.cancel (H:=forest v) (by rw [zero_mul];exact hh) (forest_start v)

end StanleyM3.M3
