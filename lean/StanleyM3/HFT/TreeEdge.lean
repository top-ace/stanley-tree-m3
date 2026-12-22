module
public import StanleyM3.HFT.LowWeights
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.Eliminate
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {j r d n i : ℕ} {u v c β γ : E} {A B P Q : E[X]}

variable [CharZero E] {π : R →+* E} {x y z V W : RTree}
variable {s t : Multiset RTree}
variable {Q' : E[X]}

structure Link (π : R →+* E) (n j : ℕ) (c β γ : E) (x V y W : RTree)
    (P Q Q' : E[X]) : Prop where
  left : Vertex π n j c β γ x V P Q
  right : Vertex π n j c β γ y W P Q'
  ne : x ≠ y
  upper : ∀ i, j < i → y.L.coeff i = x.L.coeff i

def M (π : R →+* E) (V W : RTree) := V.D.map π - W.D.map π
def delta (π : R →+* E) (j : ℕ) (x y : RTree) := π (theta j x) - π (theta j y)

omit [CharZero E] in
theorem bb_sub (π : R →+* E) (j : ℕ) (x y V W : RTree) :
    bb π j x V - bb π j y W = M π V W + C (delta π j x y) := by
  rw [bb,bb,M,delta,map_sub]
  ring

omit [CharZero E] in
theorem M_comp (h : V.order ≤ r) (h' : W.order ≤ r) (π : R →+* E) :
    L r (π ∘ p) (M π V W) = 0 := by
  rw [M,L_sub,L_tree π h,L_tree π h',sub_self]

omit [CharZero E] in
theorem Link.diff (h : Link π n j c β γ x V y W P Q Q') :
    x.D.map π - y.D.map π = (C (π (p j))-P)*(bb π j x V-bb π j y W) := by
  rw [h.left.expand,h.right.expand,translated_same h.left.order h.right.order h.upper]
  linear_combination (h.left.form.gap h.right.form).2

omit [CharZero E] in
theorem Link.cap (h : Link π n j c β γ x V y W P Q Q') :
    (aa π j x-aa π j y).natDegree ≤ j := by
  rw [aa,aa,← Polynomial.map_sub]
  exact natDegree_map_le.trans (num_le h.upper)

omit [CharZero E] in
theorem Vertex.theta (h : Vertex π n j c β γ x V P Q) :
    (aa π j x).coeff j = π (High.theta j x) := by
  have := h.hj
  have := h.order
  rw [aa,coeff_map,high_coeff h.short (by omega) _ le_rfl]; rfl

omit [CharZero E] in
theorem Link.positive (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    0 < (M π V W).natDegree := by
  have hj := h.left.hj
  have hv := h.left.size
  have hw := h.right.size
  by_contra! hz
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
  have hl := M_comp (by omega : V.order ≤ 2*n) (by omega : W.order ≤ 2*n) π
  rw [he,L_C,neg_eq_zero] at hl
  have hm := he.trans (by rw [hl,map_zero])
  have hb : bb π j x V - bb π j y W = C (delta π j x y) := by rw [bb_sub,hm,zero_add]
  have ha : (aa π j x-aa π j y).natDegree < j := by
    rw [(h.left.form.gap h.right.form).2,hb,natDegree_neg]
    exact (natDegree_mul_le).trans_lt (by rw [natDegree_C,h.left.form.dp]; omega)
  have he' := coeff_eq_zero_of_natDegree_lt ha
  rw [coeff_sub,h.left.theta,h.right.theta] at he'
  have hd := h.diff
  rw [hb,delta,he',map_zero,mul_zero] at hd
  exact h.ne (same_D hi h.left.hj' h.left.order h.right.order h.left.short
    h.right.short (sub_eq_zero.mp hd))

omit [CharZero E] in
theorem Link.degree (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    (aa π j x-aa π j y).natDegree = n + (M π V W).natDegree := by
  have hd : (bb π j x V-bb π j y W).natDegree = (M π V W).natDegree := by
    rw [bb_sub,natDegree_add_C]
  have hl := hd.trans_gt (h.positive hi)
  rw [(h.left.form.gap h.right.form).2,natDegree_neg,natDegree_mul
    (ne_zero_of_natDegree_gt (h.left.form.dp.symm ▸ h.left.form.pos)) (ne_zero_of_natDegree_gt hl),
    h.left.form.dp,hd]

theorem Link.low_lead (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    c ∈ lower π n := by
  have ha : (aa π j x-aa π j y).leadingCoeff ∈ lower π n := by
    rw [leadingCoeff,coeff_sub]
    have hd := h.degree hi
    exact sub_mem (high_aa π h.left.order h.left.hj (by omega))
      (high_aa π h.right.order h.right.hj (by omega))
  have hb := (low_bb π h.left.order h.left.hj h.left.hj' h.left.size).sub
    (low_bb π h.right.order h.right.hj h.right.hj' h.right.size)
  let D := bb π j x V-bb π j y W
  have hn : D.leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    apply ne_zero_of_natDegree_gt
    rw [show D = _ from bb_sub π j x y V W,natDegree_add_C]
    exact h.positive hi
  rw [(h.left.form.gap h.right.form).2,leadingCoeff_neg,leadingCoeff_mul,h.left.form.lp] at ha
  have hl : -(-(c*D.leadingCoeff)) / D.leadingCoeff ∈ lower π n := div_mem (neg_mem ha) (hb _)
  rwa [neg_neg,mul_div_cancel_right₀ _ hn] at hl

theorem Link.side (hi : Independent π (2*n)) (h : Link π n j c β γ x V y W P Q Q') :
    Side π (2*n) j n (π (p j) - shift c β) (P-C (shift c β))
      (M π V W) (delta π j x y) := by
  have hj := h.left.hj
  have hj' := h.left.hj'
  have hv := h.left.size
  have hw := h.right.size
  refine ⟨by rw [natDegree_sub_C,h.left.form.dp],h.left.form.pos,h.positive hi,
    (h.degree hi).symm.trans_le h.cap,hj',?_,?_,?_,M_comp (by omega) (by omega) π,?_⟩
  · exact h.left.form.centered (h.low_lead hi) (fun _ => high_aa π h.left.order hj)
      (low_bb π h.left.order hj hj' hv) (h.left.slope.2.trans_lt (by omega))
  · exact (low_D π (by omega : V.order ≤ n)).sub (low_D π (by omega : W.order ≤ n))
  · have hc (y : RTree) (hy : y.order = 2*n) : π (theta j y) ∈ lower π n :=
      theta_cut hy hj' (by omega) (n := n) (by omega) (by omega) ▸ low_mem π _ _
    exact sub_mem (hc _ h.left.order) (hc _ h.right.order)
  · have e := h.diff
    rw [bb_sub] at e
    rw [map_sub,show (P-C (shift c β)-(C (π (p j))-C (shift c β))) *
        (M π V W+C (delta π j x y)) = y.D.map π - x.D.map π by linear_combination e,
      L_sub,L_tree π h.left.order.le,L_tree π h.right.order.le,sub_self]

end StanleyM3.HFT.Eliminate
