module
public import StanleyM3.Obstruction.ForcedData
public import StanleyM3.Obstruction.UnusedMark

/-! ## The two degrees in the original polynomial

No information is lost by substituting at the free root. We first
recover the support of the original coefficient, then express the
result directly on the exponent vectors of the two polynomials. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Details
open Polynomial Obstruction

variable {w : Window} {c : ℕ → ℕ} {q j m i d : ℕ} {β δ lam : ℚ}
variable {T J E : R} {ν μ σ : Exp}

/-- Equality of the monomials left after omitting P,U,x,z. -/
def SameOutside (w : Window) (μ ν : Exp) : Prop :=
  ∀ b, b ≠ w.k → b ≠ w.r → b ≠ w.a → b ≠ w.a-w.k → μ b = ν b

namespace TwoDeg
variable (h : Forced w c q β δ lam T J E) (hp : Packing w)
include h hp

theorem unmarked (hn : J.coeff μ ≠ 0) : clean w μ := by
  have hx := h.first.noX _ hn
  refine ⟨hx,?_⟩
  have hb := h.first.bound _ hn
  by_contra hz
  have ho : μ (w.a-w.k) = 1 := by omega
  obtain ⟨ν,hν,he⟩ := tag_decompose w.diff μ
  rw [hx,ho,tag,Finsupp.single_zero,add_zero] at he
  rw [he] at hn
  have hv : eligible w ν := ⟨hν,(h.first.onlyLow _ hν hn).1⟩
  have hm := h.grade _ hn
  rw [map_add,Finsupp.weight_single,h.signal.unit.z,smul_zero,add_zero] at hm
  exact hn (h.no_mark hp hv hm)

theorem independent : w.a-w.k ∉ J.vars := by
  intro hv
  obtain ⟨μ,hμ,hm⟩ := (MvPolynomial.mem_vars_iff_mem_support _).mp hv
  exact (Finsupp.mem_support_iff.mp hm)
    (unmarked h hp (MvPolynomial.mem_support_iff.mp hμ)).2

theorem raw_support (hν : eligible w ν) (hm : Finsupp.weight c ν + m = q)
    (hf : flat w β ν J ≠ 0) (hj : j ≤ m+(w.n+2)) (hi : i ≤ d)
    (ht : pick w (tag w.k w.r ν (m+(w.n+2)-j) j) T d i ≠ 0) :
    d = w.n+1 ∨ d = w.n+2 := by
  let μ := tag w.k w.r ν (m+(w.n+2)-j) j
  let W := original w ν (m+(w.n+2))
  have hμ : clean w μ := hν.clean_tag _ _
  have hw : W j = orig μ := original_tag w ν hj
  have ⟨hpos,hb⟩ := h.limits hν hm hf
  have hmin : w.k*(w.n+2) < orig μ := by
    rw [← hw]
    unfold W original
    rw [Nat.mul_add w.k m (w.n+2)]
    omega
  have hk := (Nat.le_mul_of_pos_right w.k (show 0 < w.n+2 by omega)).trans hmin.le
  have he : upper (flat w β ν J) w.n j = C (β⁻¹^j) * (rootMap w T).coeff μ := by
    have hh := h.signal.unit.channel_coeff h.signal.grade hν
      (m := m+(w.n+2)) (by omega) β j
    rw [h.gather_value,h.flat hp hν hm,column_swap,ite_eq_left hj] at hh
    exact hh
  have hs := column_bound (flat w β ν J) (w.n+2) j
  change (upper (flat w β ν J) w.n j).natDegree ≤ w.n+2 at hs
  rw [he,natDegree_C_mul (pow_ne_zero _ (inv_ne_zero h.beta))] at hs
  have hz := no_top h.signal.marks hμ h.signal.weight hmin hs
  obtain ⟨F,D,heq⟩ := h.signal.equation
  have hne : upper (flat w β ν J) w.n j ≠ 0 := by
    intro hzero
    rw [he] at hzero
    have hv := (mul_eq_zero.mp hzero).resolve_left
      (C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero h.beta)))
    exact ht (heq.zero_all hμ hk h.signal.marks hz hv d i hi)
  obtain ⟨hl,hu⟩ := upper_range hne
  have hlo : w.s < orig μ := by
    rw [← hw]
    exact (hb.first_large hp hf (h.books hp hν hm hf)).trans_le (hb.mono hl)
  have hhi : orig μ < 2*w.a := by
    rw [← hw]
    exact (hb.mono hu).trans_lt (hb.top.trans_le (by have := hp.total; omega))
  have hd : d ≤ w.n+2 := by
    by_contra! hlt
    rcases (show w.n+3 ≤ d by omega).eq_or_lt with h₀ | h₀
    · subst d; exact ht (hz i hi)
    exact ht (h.signal.marks.below hμ h₀ hi)
  have hh := (heq.allowed hμ hk hlo hz hd hi ht).degree hhi
  omega

omit h hp in
theorem restore (hs : eligible w σ) (hv : SameOutside w σ ν) :
    ν = marked w (tag w.k w.r σ (ν w.k) (ν w.r)) (ν w.a+ν (w.a-w.k)) (ν (w.a-w.k)) := by
  ext b
  by_cases ha : b = w.a
  · subst b
    rw [marked_x (hs.clean_tag _ _),Nat.add_sub_cancel]
  by_cases hz : b = w.a-w.k
  · subst b
    rw [marked_z (hs.clean_tag _ _)]
  rw [marked,Finsupp.add_apply,Finsupp.single_eq_of_ne hz,add_zero,
    Finsupp.add_apply,Finsupp.single_eq_of_ne ha,add_zero]
  by_cases hk : b = w.k
  · subst b; rw [tag_a w.kne hs.2]
  by_cases hr : b = w.r
  · subst b; rw [tag_z w.kne hs.2]
  rw [tag,Finsupp.add_apply,Finsupp.single_eq_of_ne hr,add_zero,
    Finsupp.add_apply,Finsupp.single_eq_of_ne hk,add_zero,hv b hk hr ha hz]

theorem base (hj : J.coeff μ ≠ 0) (hv : SameOutside w μ ν) :
    ∃ σ, eligible w σ ∧ SameOutside w σ ν ∧
      Finsupp.weight c σ + (μ w.k + μ w.r) = q ∧ flat w β σ J ≠ 0 := by
  obtain ⟨σ,hs,he⟩ := tag_decompose w.kne μ
  have h₁ := (unmarked h hp hj).1
  have h₂ := (unmarked h hp hj).2
  have h₃ : eligible w σ := by
    have ha : tag w.k w.r σ (μ w.k) (μ w.r) w.a = 0 := he ▸ h₁
    have hz : tag w.k w.r σ (μ w.k) (μ w.r) (w.a-w.k) = 0 := he ▸ h₂
    simp only [tag,Finsupp.add_apply,Nat.add_eq_zero_iff] at ha hz
    exact ⟨⟨ha.1.1,hz.1.1⟩,hs⟩
  have h₄ : J.coeff (tag w.k w.r σ (μ w.k) (μ w.r)) ≠ 0 := by rw [← he]; exact hj
  have hm := h.grade _ h₄
  rw [tag_cost,h.signal.unit.k,h.signal.unit.r,one_mul,one_mul,add_assoc] at hm
  refine ⟨σ,h₃,?_,hm,?_⟩
  · intro b hk hr ha hz
    have h₅ := hv b hk hr ha hz
    conv_lhs at h₅ => rw [he,tag,Finsupp.add_apply,Finsupp.single_eq_of_ne hr,add_zero,
      Finsupp.add_apply,Finsupp.single_eq_of_ne hk,add_zero]
    exact h₅
  intro hz
  have hh := h.first.flat_coeff h.signal.unit h.grade h₃ hm β (μ w.r)
  rw [hz,coeff_zero,ite_eq_left (by omega),Nat.add_sub_cancel] at hh
  exact (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h.beta)) h₄) hh.symm

theorem support (hj : J.coeff μ ≠ 0) (ht : T.coeff ν ≠ 0) (hv : SameOutside w μ ν) :
    ν w.a + ν (w.a-w.k) = w.n+1 ∨ ν w.a + ν (w.a-w.k) = w.n+2 := by
  obtain ⟨σ,hs,hv',hm,hf⟩ := base h hp hj hv
  have hn : pick w (tag w.k w.r σ (ν w.k) (ν w.r)) T (ν w.a+ν (w.a-w.k)) (ν (w.a-w.k)) ≠ 0 := by
    rw [pick,← restore hs hv']; exact ht
  have hq := h.signal.grade _ hn
  rw [marked_cost h.signal.unit.x h.signal.unit.z,tag_cost,h.signal.unit.k,h.signal.unit.r,
    one_mul,one_mul] at hq
  apply raw_support h hp hs hm hf (j := ν w.r) (i := ν (w.a-w.k)) (by omega) (by omega)
  rwa [show μ w.k+μ w.r+(w.n+2)-ν w.r = ν w.k by omega]

end TwoDeg

/-- Separation of the two degrees, before any change of variables.
Here N = w.n + 2. The other exponents of the two selected monomials
coincide, and the powers of P,U need not coincide. -/
theorem twodeg (h : Forced w c q β δ lam T J E) (hp : Packing w) :
    w.a-w.k ∉ J.vars ∧
    ∀ μ ∈ J.support, ∀ ν ∈ T.support, SameOutside w μ ν →
      ν w.a + ν (w.a-w.k) = w.n+1 ∨ ν w.a + ν (w.a-w.k) = w.n+2 := by
  refine ⟨TwoDeg.independent h hp,fun _ hμ _ hν => ?_⟩
  exact TwoDeg.support h hp (MvPolynomial.mem_support_iff.mp hμ)
    (MvPolynomial.mem_support_iff.mp hν)

/-- The corresponding coefficient of D₁ is also independent of z.
Its extra unit of cost must be paid in P or U. -/
theorem forced_next (h : Forced w c q β δ lam T J E) (hp : Packing w)
    (hj : J.coeff μ ≠ 0) (he : E.coeff ν ≠ 0) (hv : SameOutside w μ ν) :
    ν (w.a-w.k) = 0 := by
  obtain ⟨σ,hs,hv',hm,_⟩ := TwoDeg.base h hp hj hv
  have hb := h.second.bound _ he
  have hx := h.second.noX _ he
  by_contra hn
  have hz : ν (w.a-w.k) = 1 := by omega
  have H := TwoDeg.restore hs hv'
  conv_rhs at H => rw [hx,hz,zero_add,marked,Nat.sub_self,Finsupp.single_zero,add_zero]
  have H' : E.coeff (tag w.k w.r σ (ν w.k) (ν w.r) + Finsupp.single (w.a-w.k) 1) ≠ 0 := by
    rw [← H]; exact he
  have ⟨hk,hr⟩ := (h.second.onlyLow _ (hs.clean_tag _ _) H').1
  rw [tag_a w.kne hs.2] at hk
  rw [tag_z w.kne hs.2] at hr
  have hq := h.next _ H'
  rw [map_add,Finsupp.weight_single,h.signal.unit.z,smul_zero,add_zero,
    tag_cost,h.signal.unit.k,h.signal.unit.r,one_mul,one_mul] at hq
  omega

end StanleyM3.Details
