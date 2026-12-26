module
public import StanleyM3.Obstruction.CostAlgebra

/-! First-order parts under the three assignments of costs. The other
linear terms are common and disappear in cross differences. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial RTree
open M3 (part cost Free tailQ)
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self pderiv_comm constantCoeff)
open StanleyM3.Path (number)

variable {g : Candidates} {d : ℕ → ℕ} {i j a k t : ℕ} {x y : RTree}

theorem tail_bound (hx : x.order = a) : (wt (tailQ x)).natDegree ≤ a := by
  rw [tailQ,hx,map_sub,wt_p]
  exact (natDegree_sub_le ..).trans
    (max_le ((bounds x).1.trans_eq hx) (natDegree_C_mul_X_pow_le ..))

theorem tail_no_x (hx : x.order = a) : pderiv a (tailQ x) = 0 := by
  rw [tailQ,hx,map_sub,M3.top_deriv hx,p,pderiv_X_self,sub_self]

theorem tail_pd (x : RTree) (i : ℕ) :
    constantCoeff (pderiv i (tailQ x)) = (number x i : ℚ) := by
  rw [Centroid.single_deriv,tailQ,Q_eq,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Path.number_coeff,Centroid.coeff_U,
    MvPolynomial.coeff_single_X]
  simp [eq_comm]

theorem layer_k (hd : Free a k d) (hk : d k = t) (hx : x.order = a) :
    pderiv k (part d t (tailQ x)) = (number x k : R) +
      ((number x k : R) + number x (a-k)) * p (a-k) := by
  have hh := hd.half
  rw [pd_part_eq hk,hd.affine ((M3.pd_bound (tail_bound hx) _).trans (Nat.sub_le _ _))
    (by rw [pderiv_comm,tail_no_x hx,map_zero]),pderiv_comm,tail_pd,
    HighCol.mixed_on_tail hd.pos hh hx,map_add,map_natCast,map_natCast,map_add,
    map_natCast,map_natCast,map_natCast]

theorem layer_above (hd : Free a k d) (hc : d i = t) (hx : x.order = a) (hi : k < i) :
    pderiv i (part d t (tailQ x)) = (number x i : R) := by
  rw [pd_part_eq hc,hd.low ((M3.pd_bound (tail_bound hx) i).trans_lt
    (by have := hd.half; omega)),tail_pd,map_natCast]

def lin (g : Candidates) (x : RTree) : R :=
  (number x g.k : R) * (p g.k * (1+p g.z)) + (number x g.r : R) * p g.r

structure Direction (g : Candidates) (d : ℕ → ℕ) (t : ℕ) : Prop where
  free : Free g.a g.k d
  pos : 0 < t
  k : d g.k = t
  r : d g.r = t
  loc : ∀ i, d i = t → i = g.k ∨ g.r ≤ i
  gap : ∀ i, 0 < d i → d i < t → ∀ j, 0 < d j → t - d i < d j

theorem Direction.linear (h : Direction g d t) (x : RTree) : HasCost d t (lin g x) := by
  have hk : HasCost d t (p g.k) := h.k ▸ cost_pure_var d _
  have hr : HasCost d t (p g.r) := h.r ▸ cost_pure_var d _
  have hz : HasCost d 0 (p g.z) := h.free.z ▸ cost_pure_var d _
  have ha := hk.mul ((cost_one d).add hz)
  have hs (j : ℕ) : sc j = (j : R) := map_natCast _ _
  unfold lin
  rw [← hs,← hs]
  exact (ha.scale _).add (hr.scale _)

theorem Direction.linear_pd (h : Direction g d t) (x : RTree) (hi : 0 < d i) :
    pderiv i (lin g x) =
      (if i = g.k then (number x g.k : R) * (1+p g.z) else 0) +
      (if i = g.r then (number x g.r : R) else 0) := by
  have hz : g.z ≠ i := by intro e; subst i; exact hi.ne h.free.z.symm
  simp only [lin,map_add,pderiv_mul,p,pderiv_X_of_ne hz,show ∀ j : ℕ, pderiv i (j:R) = 0 by simp,
    MvPolynomial.pderiv_one,add_zero,mul_zero,zero_mul,zero_add]
  by_cases h₁ : i = g.k
  · subst i
    simp [g.kr.ne,g.kr.ne.symm]
  by_cases h₂ : i = g.r
  · subst i
    simp [g.kr.ne,g.kr.ne.symm]
  simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]

theorem Direction.difference (h : Direction g d t) (hx : x ∈ g.B) (hy : y ∈ g.B) :
    part d t (tailQ y) - part d t (tailQ x) = lin g y - lin g x := by
  apply (HasCost.sub (cost_part d t _) (cost_part d t _)).eq
    ((h.linear _).sub (h.linear _)) h.pos
  intro i hi
  rw [map_sub,map_sub,h.linear_pd _ hi,h.linear_pd _ hi]
  have ho := g.cmp.maximal x hx
  have hp := g.cmp.maximal y hy
  by_cases hik : i = g.k
  · subst i
    rw [layer_k h.free h.k hp,layer_k h.free h.k ho,ite_eq_left rfl,ite_eq_left rfl,
      ite_eq_right g.kr.ne,ite_eq_right g.kr.ne]
    have he : number y (g.a-g.k) = number x (g.a-g.k) := g.limits.complement y hy x hx
    rw [he]
    ring
  rw [ite_eq_right hik,ite_eq_right hik]
  by_cases hir : i = g.r
  · subst i
    rw [layer_above h.free h.r hp g.kr,layer_above h.free h.r ho g.kr]
    simp
  rw [ite_eq_right hir,ite_eq_right hir,add_zero,sub_self]
  rcases lt_trichotomy (d i) t with hh|hh|hh
  · rw [pd_part,pd_part,ite_eq_left hh.le,ite_eq_left hh.le,
      part_gap (h.gap i hi hh) (by omega),part_gap (h.gap i hi hh) (by omega),sub_self]
  · have hi' : g.r < i := lt_of_le_of_ne ((h.loc i hh).resolve_left hik) (Ne.symm hir)
    have he : number y i = number x i := g.limits.above i hi' y hy x hx
    rw [layer_above h.free hh hp (g.kr.trans hi'),layer_above h.free hh ho (g.kr.trans hi'),
      he,sub_self]
  rw [pd_part_zero hh,pd_part_zero hh,sub_self]

theorem Candidates.final_direction (g : Candidates) : Direction g g.finalCost 1 := by
  refine ⟨g.final_free,one_pos,g.price_k ..,g.price_r ..,?_,by intros; omega⟩
  intro i hi
  unfold finalCost Candidates.price at hi
  split_ifs at hi <;> omega

theorem Candidates.last_direction (g : Candidates) : Direction g g.lastCost 1 := by
  refine ⟨g.last_free,one_pos,g.price_k ..,g.price_r ..,?_,by intros; omega⟩
  intro i hi
  unfold lastCost Candidates.price at hi
  split_ifs at hi <;> omega

theorem Candidates.probe_gap (g : Candidates) (i : ℕ) (hi : 0 < g.probeCost i) :
    3 ≤ g.probeCost i := by
  unfold probeCost Candidates.price at *
  split_ifs at * <;> omega

theorem Candidates.probe_direction (g : Candidates) : Direction g g.probeCost 4 := by
  refine ⟨g.probe_free,by decide,g.price_k ..,g.price_r ..,?_,?_⟩
  · intro i hi
    unfold probeCost Candidates.price at hi
    split_ifs at hi <;> omega
  intro i hi _ j hj
  have := g.probe_gap i hi
  have := g.probe_gap j hj
  omega

theorem Candidates.probe_small (g : Candidates) (ht : 0 < t) (ht' : t < 3) (F : R) :
    part g.probeCost t F = 0 :=
  part_gap (fun i hi => ht'.trans_le (g.probe_gap i hi)) ht F

theorem Candidates.probe_three (g : Candidates) (hx : x ∈ g.B) (hy : y ∈ g.B) :
    part g.probeCost 3 (tailQ y) = part g.probeCost 3 (tailQ x) := by
  apply (cost_part g.probeCost 3 _).eq (cost_part _ _ _) (by decide)
  intro i hi
  rcases (g.probe_gap i hi).eq_or_lt with he|he
  · have hi' : g.r < i := by
      unfold probeCost Candidates.price at he
      split_ifs at he <;> omega
    have hv : number y i = number x i := g.limits.above i hi' y hy x hx
    rw [layer_above g.probe_free he.symm (g.cmp.maximal _ hy) (g.kr.trans hi'),
      layer_above g.probe_free he.symm (g.cmp.maximal _ hx) (g.kr.trans hi'),hv]
  rw [pd_part_zero he,pd_part_zero he]

theorem Candidates.probe_five (g : Candidates) (F : R) : part g.probeCost 5 F = 0 := by
  apply (cost_part g.probeCost 5 _).zero (by decide)
  intro i hi
  rw [pd_part]
  split
  · apply g.probe_small
    · unfold probeCost Candidates.price at *
      split_ifs at * <;> omega
    have := g.probe_gap i hi
    omega
  rfl

end StanleyM3.Obstruction
