module
public import StanleyM3.HFT.TreeEdge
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

omit [CharZero E] in
theorem shifted_cap (h : Vertex π n j c β γ x V P Q) :
    (P-C (shift c β)+(Q-C (shift c β))).natDegree + j ≤ n+n := by
  rw [show P-C (shift c β)+(Q-C (shift c β)) =
    P+Q-C (shift c β+shift c β) by rw [map_add]; ring,natDegree_sub_C]
  exact h.sum_cap

/-- Only one positive match and a negative match at each of its endpoints
are needed. In particular no assumption of a simple matching graph. -/
theorem three_edges (hi : Independent π (2*n)) {z' V' W' : RTree} {Y Z : E[X]}
    (h : Link π n j c β γ x V y W P Q Q')
    (g : Link π n j (-c) β γ x V z V' Q P Y)
    (g' : Link π n j (-c) β γ y W z' W' Q' P Z) : False := by
  have l := ((g.side hi).normalize hi)
  have l' := ((g'.side hi).normalize hi)
  rw [show shift (-c) β = shift c β by rw [shift,neg_sq]; rfl] at l l'
  have eq := (h.left.form.gap h.right.form).1
  rw [bb_sub] at eq
  have hd : Q-C (shift c β)-(Q'-C (shift c β)) =
      C (c^2)*(M π V W + C (delta π j x y)) := by linear_combination eq
  have he := square_completion hi (h.side hi) l l' (shifted_cap h.left) (shifted_cap h.right)
    (pow_ne_zero _ h.left.form.nz) hd
  have hv := h.left.size
  have hw := h.right.size
  have hj := h.left.hj
  have hj' := h.left.hj'
  have ha : cut (2*n-1) (theta j x - theta j y) = theta j x - theta j y := by
    rw [map_sub,theta_cut h.left.order hj' (by omega) (by omega) (by omega),
      theta_cut h.right.order hj' (by omega) (by omega) (by omega)]
  rw [delta,← map_sub] at he
  have hVW := lift_square hi (hv.trans hw.symm) (by omega) ha he
  have hp := h.positive hi
  rw [M,hVW,sub_self,natDegree_zero] at hp
  exact lt_irrefl _ hp

section
omit [CharZero E]
variable [IsAlgClosed E] {c : K} {P Q : K[X]} {f : E[X]}

theorem first_root (h : Two f u n c P Q) : ∃ t, f.IsRoot t ∧ aeval t P = u := by
  obtain ⟨hd,_,he⟩ := edge_info P u (h.dp.symm ▸ h.pos)
  have hd' : (edge P u).degree ≠ 0 := by
    rw [degree_eq_natDegree he,hd,h.dp]
    exact_mod_cast h.pos.ne'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hd'
  refine ⟨t,?_,?_⟩
  · rw [IsRoot.def,h.eq,eval_mul,eval_mul,IsRoot.def.mp ht,zero_mul,mul_zero]
  rwa [IsRoot.def,edge,eval_sub,eval_map_algebraMap,eval_C,sub_eq_zero] at ht

omit [IsAlgClosed E] in
theorem root_sign [CharZero K] {t : E} {P' : K[X]} (h : Two f u n c P Q)
    (ht : f.IsRoot t) (ha : Transcendental K t)
    (hp : aeval t P' = u) (hl : P'.leadingCoeff = c) : P' = P := by
  have hn : algebraMap K E (-(c^2)⁻¹) ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr
      (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h.nz)))
  rw [IsRoot.def,h.eq,eval_mul,eval_C,mul_eq_zero] at ht
  have h₀ := ht.resolve_left hn
  simp only [edge,eval_mul,eval_sub,eval_map_algebraMap,eval_C,mul_eq_zero,sub_eq_zero] at h₀
  rcases h₀ with e|e
  · exact transcendental_iff_injective.mp ha (hp.trans e.symm)
  have he := transcendental_iff_injective.mp ha (hp.trans e.symm)
  rw [he,h.lq] at hl
  exact (h.nz (neg_eq_self.mp hl)).elim
end
end StanleyM3.HFT.Eliminate
