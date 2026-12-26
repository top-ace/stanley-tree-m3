module
public import StanleyM3.Cross.PriceShift

/-! Extracting the coefficient with one order-a mark and all remaining marks directed along the paired slope. -/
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


open Pairing (CostLow Op)
open Module.End
variable {D : ℕ → ℕ} {z : RTree}

theorem close_power (ha : D a=0) (hz : D r=0)
    (hh : CostLow D n F) (he : pderiv a (part D n F)=0) (z : RTree) (j : ℕ) :
    CostLow D n ((relative a r z ^ j) F) ∧
      part D n ((relative a r z ^ j) F) = pd r j (part D n F) := by
  induction j generalizing F with
  | zero => rw [pow_zero];exact ⟨hh,rfl⟩
  | succ j ih =>
    rw [pow_succ,mul_apply_eq_comp]
    obtain ⟨h₁,h₂⟩ := close_z ha hz hh he z
    have h₃ : pderiv a (part D n (relative a r z F))=0 := by
      rw [h₂,MvPolynomial.pderiv_comm,he,map_zero]
    obtain ⟨h₄,h₅⟩ := ih h₁ h₃
    rw [h₂] at h₅
    exact ⟨h₄,h₅⟩

theorem normalized_top (ha : D a=0) (hz : D r=0) (hr : r ≠ a)
    (hA : A≠0) (haA : pderiv a A=0) (hrA : pderiv r A=0)
    (haB : pderiv a B=0) (hrB : pderiv r B=0) (hh : CostLow D n F)
    (he : A*part D n F = -(B*p r^j*(p a+p r))) (z : RTree) :
    CostLow D n ((relative a r z ^ j) (pderiv a F)) ∧
      A*part D n ((relative a r z ^ j) (pderiv a F)) = -B*j.factorial := by
  have h₁ := congrArg (pderiv a) he
  rw [pderiv_mul,haA,zero_mul,zero_add,zero_part ha,map_neg,pderiv_mul,pderiv_mul,
    haB,zero_mul,MvPolynomial.pderiv_pow,p,pderiv_X_of_ne hr,mul_zero,mul_zero,
    zero_add,zero_mul,map_add,pderiv_X_self,pderiv_X_of_ne hr,add_zero,mul_one,
    zero_add,← neg_mul] at h₁
  have h₂ := congrArg (pderiv a) h₁
  rw [pderiv_mul,haA,zero_mul,zero_add,pderiv_mul,map_neg,haB,neg_zero,zero_mul,
    MvPolynomial.pderiv_pow,pderiv_X_of_ne hr,mul_zero,mul_zero,zero_add] at h₂
  obtain ⟨h₃,h₄⟩ := close_power ha hz (zero_partial ha hh)
    ((mul_eq_zero.mp h₂).resolve_left hA) z j
  refine ⟨h₃,?_⟩
  rw [h₄,← pd_const_mul hrA,h₁,pd_const_mul (by rw [map_neg,hrB,neg_zero]),pd_pow]

def Extracted (n : ℕ) (A B F : R) : Prop :=
  Agree n F 0 ∧ A*layer F n = B

theorem extracted (hd : ∀ i,D i ≤ i) (hf : CostLow D n F) (ha : Pure d A)
    (hb : Pure (d+n) B) (he : A*part D n F=B) : Extracted n A B F := by
  have hh := hf.original hd
  refine ⟨hh,?_⟩
  have h₁ := congrArg (fun G => layer G (d+n)) he
  change layer _ _ = layer _ _ at h₁
  rwa [leading_product (Pairing.weight_pure ha).low (part_interval D n hh),
    layer_self ha,first_cost_layer hd hf,layer_self hb] at h₁

theorem negative_times (hb : Pure n B) (j : ℕ) : Pure n (-B*j.factorial) := by
  rw [Pure,map_mul,map_neg,hb,map_natCast,map_mul,map_neg,map_natCast]
  ring


def jetTop1 (a k j : ℕ) (x : Fin m → RTree) (b : Fin m) (F : R) : R :=
  (relative a (a-k) (x b)^(m-2)) (pderiv a (relative a (a-j) (x b) F))

def jetTop2 (a k j : ℕ) (x : Fin m → RTree) (b : Fin m) (F : R) : R :=
  (relative a (a-k) (x b)^(m-3)) (pderiv a (relative a (a-j) (x b)
    (relative a (a-j) (x b) F)))

include q

theorem Edge.extract1 (ht : t ≠ b) :
    Extracted (w-g) (fixedR a k H x b t) (-D1 a j H g k x y b t*(m-2).factorial)
      (jetTop1 a k j x b (core l h)) := by
  have hk := q.positive
  have he := q.lift1 ht
  rw [← (q.paid1 b).2] at he
  have hx := q.head_fixed b t (Nat.sub_le a k) (.inl rfl)
  have hz := q.head_fixed b t le_rfl (.inr rfl)
  have hh := normalized_top (price_a ..) q.price_z (by have := q.half;omega)
    (q.fixedR_ne ht) hx.1 hz.1 (q.der_fixed b t (.inl rfl)).1
    (q.der_fixed b t (.inr rfl)).1 (q.paid1 b).1 he (x b)
  apply extracted (price_le (Nat.zero_le _)) hh.1 (q.head_regular b t).1 _ hh.2
  rw [show H+(w-g)=H-g+w by have := q.twog;have := q.reduce;omega]
  exact negative_times (q.d1_pure ..) _

theorem Edge.extract2 (ht : t ≠ b) :
    Extracted (w-(g+g)) (fixedR a k H x b t^2) (-D2 a j H g k x y b t*(m-3).factorial)
      (jetTop2 a k j x b (core l h)) := by
  have hk := q.positive
  have he := q.lift2 ht
  rw [← (q.paid2 b).2] at he
  have hx := q.head_fixed b t (Nat.sub_le a k) (.inl rfl)
  have hz := q.head_fixed b t le_rfl (.inr rfl)
  have hh := normalized_top (price_a ..) q.price_z (by have := q.half;omega)
    (pow_ne_zero 2 (q.fixedR_ne ht)) (by rw [sq,pderiv_mul,hx.1];ring)
    (by rw [sq,pderiv_mul,hz.1];ring) (q.der_fixed b t (.inl rfl)).2
    (q.der_fixed b t (.inr rfl)).2 (q.paid2 b).1 he (x b)
  apply extracted (price_le (Nat.zero_le _)) hh.1 (squared (q.head_regular b t).1) _ hh.2
  rw [show H+H+(w-(g+g))=(H-g)+(H-g)+w by have := q.twog;have := q.reduce;omega]
  exact negative_times (q.d2_pure ..) _

end StanleyM3.Cross
