module
public import StanleyM3.Cross.Top

/-! Both high lifts have the same nonzero zᴺ coefficient and no x. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

variable {n r d : ℕ}

structure High (a m k w : ℕ) (l h : Multiset RTree) : Prop where
  form : ∃ A B : R, Pure w A ∧ Pure w B ∧ A ≠ 0 ∧ pderiv (a-k) A = 0 ∧
    headTerm a k w l h = A*p (a-k)^(m-1) + B*p (a-k)^m

theorem high_lift (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : (m-1)*k < w) :
    High a m k w l h := by
  have hm : 0 < m := by have := q.three;omega
  let i : Fin m := ⟨0,hm⟩
  constructor
  by_cases ht : tag k (y i) = tag k (x i)
  · refine ⟨rowLead k x y i,0,lead_pure q p₀ b i,by simp [Pure],lead_ne q p₀ i,
      lead_pd q p₀ i,?_⟩
    rw [lift_high_same q p₀ b i ht hw,zero_mul,add_zero]
  refine ⟨rowLead k x y i,rowLead k x y i,lead_pure q p₀ b i,lead_pure q p₀ b i,
    lead_ne q p₀ i,lead_pd q p₀ i,?_⟩
  rw [lift_high_different q p₀ b i ht hw,mul_assoc _ _ (p (a-k)),← pow_succ,Nat.sub_add_cancel hm]

theorem layer_self (hh : Pure n F) : layer F n = F := by
  rw [layer,hh,coeff_C_mul_X_pow,ite_eq_left rfl]

theorem High.slice (g : High a m k w l h) (hm : 0 < m) (hk : k < a) :
    ∃ A, Pure w A ∧ A ≠ 0 ∧ pderiv (a-k) A = 0 ∧
      layer (headTerm a k w l h) (w+(m-1)*(a-k)) = A*p (a-k)^(m-1) := by
  obtain ⟨A,B,hA,hB,hn,hp,he⟩ := g.form
  refine ⟨A,hA,hn,hp,?_⟩
  have hh := Nat.mul_lt_mul_of_pos_right (show m-1 < m by omega) (show 0 < a-k by omega)
  rw [he,Connected.layer_add,layer_self (pure_mul hA (pure_mark _ _)),
    layer_pure_zero (pure_mul hB (pure_mark _ _)) (by omega),add_zero]

theorem High.partial (g : High a m k w l h) (ha : w < a) (hk : 0 < k) :
    pderiv a (headTerm a k w l h) = 0 := by
  obtain ⟨A,B,hA,hB,_,_,he⟩ := g.form
  have hh (n : ℕ) : pderiv a (p (a-k)^n) = 0 := by
    rw [MvPolynomial.pderiv_pow,p,pderiv_X_of_ne (show a-k ≠ a by omega),mul_zero]
  rw [he,map_add,pderiv_mul,pderiv_mul,hh,hh,pure_fixed hA ha,pure_fixed hB ha]
  simp

theorem High.detect (g : High a m k w l h) (hm : 0 < m) (hk : k < a) :
    layer (pd (a-k) (m-1) (headTerm a k w l h)) w ≠ 0 := by
  obtain ⟨A,_,hn,hp,he⟩ := g.slice hm hk
  have hh := congrArg (pd (a-k) (m-1)) he
  rw [pd_layer,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,
    pd_const_mul hp,pd_pow] at hh
  exact hh.trans_ne (mul_ne_zero hn (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem High.lower (g : High a m k w l h) (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) :
    (m-1)*k+s < w := by
  have hk : k < a := by have := q.half;omega
  obtain ⟨A,_,hn,_,he⟩ := g.slice (by have := q.three;omega) hk
  have ht := head_low q b hw
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel hk.le]
  by_contra! hb
  exact (he.trans_ne (mul_ne_zero hn (pow_ne_zero _ (zp _).ne_zero)))
    (layers_agree ht (by omega))

theorem High.smaller (g : High a m k w l h) (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) : u = v := by
  by_contra he
  have := g.lower q b hw
  have := (q.gap_small he).1
  omega

end StanleyM3.Cross
