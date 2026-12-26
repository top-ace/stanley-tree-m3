module
public import StanleyM3.Cross.Opening
public import StanleyM3.Pairing.Newton

/-! Reading the top polynomial in the two marks from the low lift. -/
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

theorem first_cost_layer {D : ℕ → ℕ} (hd : ∀ i, D i ≤ i) (hf : Pairing.CostLow D w F) :
    layer (part D w F) w = layer F w := by
  rw [part,(cost_graded D).comm]
  have ht : ∀ i < w, (cost D (layer F w)).coeff i = 0 := fun i hi => by
    rw [← (cost_graded D).comm,X_pow_dvd_iff.mp hf i hi]
    simp [layer]
  have hm := Pairing.cost_degree hd F w
  have he := Pairing.cost_eval D (layer F w)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hm),sum_eq_single_of_mem w
    (mem_range.mpr (Nat.lt_succ_self _)),one_pow,mul_one] at he
  · exact he
  intro j hj hne
  rw [ht j (by have := mem_range.mp hj;omega),zero_mul]

theorem top_slice (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (j t : ℕ) :
    layer (mix a (a-k) j t (headTerm a k w l h)) w =
      layer (mix a (a-k) j t (core l h)) w := by
  have hp : 0 < a-k := by have := q.half;omega
  have hc := cut_pd (cut_pd (cut_core q.toPair) q.pos le_rfl j) hp (Nat.sub_le _ _) t
  rw [headTerm,mix,pd_part b.free.x,pd_part b.free.z,part,rate_price hc]
  apply first_cost_layer (price_le (Nat.zero_le _))
  rw [Pairing.CostLow,← rate_price hc]
  exact zero_cost_pd b.free.z (zero_cost_pd b.free.x b.big _) _

theorem pd_killed (hf : pderiv a F = 0) (hn : 0 < n) : pd a n F = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change pd a n (pderiv a F) = 0
  rw [hf,pd_zero_poly]

theorem mix_monomial (hA : pderiv a A = 0) (hz : pderiv r A = 0) (hr : r ≠ a)
    (hm : j+t=m) (hm₀ : 0 < m) :
    mix a r j t (-(A*p r^(m-1)*p a)) =
      (j.factorial*t.factorial) • (if j=1 then -A else 0) := by
  have hp (n : ℕ) : pderiv a (p r^n) = 0 := by
    rw [MvPolynomial.pderiv_pow,p,pderiv_X_of_ne hr,mul_zero]
  have he : pderiv a (-(A*p r^(m-1)*p a)) = -A*p r^(m-1) := by
    rw [map_neg,pderiv_mul,pderiv_mul,hp,hA,p,pderiv_X_self]
    simp
  cases j with
  | zero =>
    rw [mix,pd_zero,ite_eq_right (by decide : 0 ≠ 1),smul_zero,
      show -(A*p r^(m-1)*p a) = (-A*p a)*p r^(m-1) by ring,
      pd_const_mul (show pderiv r (-A*p a) = 0 by
        rw [pderiv_mul,map_neg,hz,p,pderiv_X_of_ne hr.symm];simp),
      show pd r t (p r^(m-1)) = 0 by
        rw [show t=m-1+1 by omega,pd_higher],mul_zero]
  | succ j =>
    rw [mix,show pd a (j+1) (-(A*p r^(m-1)*p a)) =
      pd a j (pderiv a (-(A*p r^(m-1)*p a))) from rfl,he]
    cases j with
    | zero =>
      rw [pd_zero,ite_eq_left rfl,pd_const_mul (show pderiv r (-A) = 0 by simp [hz]),
        show m-1=t by omega,pd_pow]
      simp [nsmul_eq_mul,mul_comm]
    | succ j =>
      rw [pd_killed (show pderiv a (-A*p r^(m-1)) = 0 by rw [pderiv_mul,map_neg,hA,hp];simp)
        (by omega),pd_zero_poly,ite_eq_right (by omega),smul_zero]

def Epoly (a k : ℕ) (l h : Multiset RTree) :=
  Pairing.linProd (slope (a-k)) (fun _ => 1) l -
  Pairing.linProd (slope (a-k)) (fun _ => 1) h

theorem derivative_top (q : Mixed a m s c k l h u v) (hm : j+t=m) :
    mix a (a-k) j t (core l h) = (j.factorial*t.factorial) • (Epoly a k l h).coeff j := by
  have hh : a < 2*(a-k) := by have := q.half;omega
  rw [core,mix_sub,mix_top q.left hh (hm.trans q.lenL.symm),mix_top q.right hh (hm.trans q.lenR.symm),
    Epoly,coeff_sub,Pairing.lin_sel _ _ (show j ≤ l.card by rw [q.lenL];omega),
    Pairing.lin_sel _ _ (show j ≤ h.card by rw [q.lenR];omega),
    q.lenL,q.lenR,show m-j=t by omega,smul_sub]

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.head (i : Fin m) :
    headTerm a k w l h = -(rowLead k x y i * p (a-k)^(m-1)*p a) :=
  (different_window z.toMixed z.paired z.account' z.different).2 i

theorem Alternate.element (i : Fin m) (j : ℕ) :
    Agree w ((Epoly a k l h).coeff j) 0 ∧
      layer ((Epoly a k l h).coeff j) w = if j=1 then -rowLead k x y i else 0 := by
  by_cases hj : m < j
  · have hd : (Epoly a k l h).natDegree ≤ m :=
      (natDegree_sub_le ..).trans (max_le ((Pairing.lin_degree ..).trans_eq z.lenL)
        ((Pairing.lin_degree ..).trans_eq z.lenR))
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),
      ite_eq_right (by have := z.three;omega)]
    exact ⟨Agree.refl _ _,by simp [layer]⟩
  have hm : j+(m-j)=m := by omega
  have hv := precision z.toMixed z.account' j (m-j)
  rw [derivative_top z.toMixed hm] at hv
  have hn := mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero (m-j))
  refine ⟨Agree.cancel_smul hn (by rw [smul_zero];exact hv),?_⟩
  have he := top_slice z.toMixed z.account' j (m-j)
  have hp := lead_pure z.toMixed z.paired z.account' i
  rw [z.head i,mix_monomial (pure_fixed hp z.aw) (lead_pd z.toMixed z.paired i)
    (by have := z.positive;have := z.half;omega) hm (by have := z.three;omega),
    derivative_top z.toMixed hm,layer_smul,layer_smul,nsmul_eq_mul,nsmul_eq_mul] at he
  rw [← mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) he]
  split
  · rw [layer,map_neg,coeff_neg]
    exact congrArg Neg.neg (layer_self hp)
  simp [layer]

end StanleyM3.Cross
