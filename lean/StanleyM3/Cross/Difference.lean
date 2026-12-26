module
public import StanleyM3.Cross.Cost

/-! Contact order between upper trees and the three leading forms in a row. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem gamma_pd (k : ℕ) (hi : i < r) (x : RTree) : pderiv r (gamma k i x) = 0 := by
  rw [gamma,Connected.pderiv_layer,ite_eq_right hi.not_ge]

theorem tag_pd (hk : k < r) (x : RTree) : pderiv r (tag k x) = 0 := by
  rw [tag,Connected.pderiv_layer,ite_eq_right hk.not_ge]

theorem contact_symm (k : ℕ) (x y : RTree) : contact k x y = contact k y x := by
  rw [contact,contact,rho,rho,← neg_sub (kind k y).P,first,first,map_neg,natTrailingDegree_neg]

theorem contact_pos (hn : kind k y ≠ kind k x) : 0 < contact k x y := by
  have h₀ : Agree 1 ((kind k y).P - (kind k x).P) 0 := by
    apply agree_sub.mpr
    intro i hi
    rw [show i=0 by omega,P_zero,P_zero]
  exact h₀.le_first (sub_ne_zero.mpr (fun e => hn (P_injective e)))

theorem gamma_start (hn : kind k y ≠ kind k x) :
    Starts (contact k x y) ((kind k y).P - (kind k x).P) :=
  starts (sub_ne_zero.mpr (fun e => hn (P_injective e)))

theorem gamma_ne (hn : kind k y ≠ kind k x) :
    gamma k (contact k x y) y - gamma k (contact k x y) x ≠ 0 := by
  simpa only [gamma,layer_sub] using (gamma_start hn).2

theorem body_low (hx : x.order = a) (hi : i < a-k) :
    layer (body a k x) i = layer x.P i := by
  rw [body,layer_sub,mul_comm,layer_mul_p,ite_eq_right hi.not_ge,sub_zero]
  exact tail_prefix hx _ (by omega)

theorem with_C (hp : 0 < k) (hk : 2*k < a) (hx : x.order = a) (hy : y.order = a) :
    line a k y - line a k x = wt (tailQ y - tailQ x) +
      (C (p (a-k)) - C (p (a-k))*X^(a-k))*wt (slope (a-k) y - slope (a-k) x) := by
  rw [line_eq hx hp hk,line_eq hy hp hk,body,body]
  simp only [map_sub,map_mul,wt_p]
  ring

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.contact_lt (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : kind k y ≠ kind k x) :
    contact k x y < k :=
  rho_lt (q.kind_order hx) (q.kind_order hy) hn.symm

theorem Mixed.slope_layer (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < k) :
    layer (slope (a-k) y - slope (a-k) x) i = gamma k i y - gamma k i x := by
  have hy' := truncate_Q (kind k y)
  have hx' := truncate_Q (kind k x)
  rw [q.kind_order hy] at hy'
  rw [q.kind_order hx] at hx'
  rw [q.slope_sub hx hy,Connected.layer_add,layer_sub,tag,tag,
    upper_low y hi,upper_low x hi,sub_self,zero_add,layer_sub,hy' _ hi,hx' _ hi]
  rfl

theorem Mixed.coeff_low (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < k) :
    (line a k y-line a k x).coeff i = p (a-k)*(gamma k i y-gamma k i x) := by
  have hl : i < a-k := by have := q.half; omega
  rw [line_eq (q.maximal x hx) q.positive q.half,line_eq (q.maximal y hy) q.positive q.half,
    coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,← q.slope_layer hx hy hi,
    layer_sub]
  change layer _ _ + _ - (layer _ _ + _) = _
  rw [body_low (q.maximal y hy) hl,body_low (q.maximal x hx) hl,
    show layer y.P i = layer x.P i from q.failure.prefix i hi y hy x hx]
  simp [layer,mul_sub]

theorem Mixed.outside (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : kind k y ≠ kind k x) :
    At (line a k y-line a k x) (contact k x y)
      (p (a-k)*(gamma k (contact k x y) y - gamma k (contact k x y) x)) := by
  have hi := q.contact_lt hx hy hn
  refine ⟨X_pow_dvd_iff.mpr (fun i hi' => ?_),q.coeff_low hx hy hi⟩
  rw [q.coeff_low hx hy (hi'.trans hi),gamma,gamma,← layer_sub,
    agree_zero.mp (gamma_start hn).1 i hi',mul_zero]

theorem Mixed.inside (hx : x ∈ l+h) (hy : y ∈ l+h) (he : kind k y = kind k x) :
    At (line a k y-line a k x) k ((1+p (a-k))*(tag k y-tag k x)) := by
  refine ⟨X_pow_dvd_iff.mpr (fun i hi => ?_),?_⟩
  · rw [q.coeff_low hx hy hi,gamma,gamma,he,sub_self,mul_zero]
  have hl : k < a-k := by have := q.half; omega
  have hs : slope (a-k) y - slope (a-k) x = tag k y-tag k x := by
    rw [q.slope_sub hx hy,he,sub_self,add_zero]
  rw [line_eq (q.maximal x hx) q.positive q.half,line_eq (q.maximal y hy) q.positive q.half,
    add_sub_add_comm,← mul_sub,← map_sub wt (slope (a-k) y),hs,coeff_add,coeff_sub,coeff_C_mul,map_sub,
    tag,tag,layer_pure,layer_pure,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    ite_eq_left rfl,ite_eq_left rfl]
  change layer _ _ - layer _ _ + _ = _
  rw [body_low (q.maximal y hy) hl,body_low (q.maximal x hx) hl,add_mul,one_mul]

theorem Mixed.equal_tag (hx : x ∈ l+h) (hy : y ∈ l+h) (he : kind k y = kind k x)
    (ht : tag k y = tag k x) :
    line a k y-line a k x = wt (tailQ y - tailQ x) := by
  rw [with_C q.positive q.half (q.maximal x hx) (q.maximal y hy),
    q.slope_sub hx hy,he,ht,sub_self,sub_self,add_zero,map_zero,mul_zero,add_zero]

end StanleyM3.Cross
