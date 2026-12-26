module
public import StanleyM3.Disjoint.Cancel

/-! The coefficient at p+σ of the two opposite B-increments. The
common correction cancels at that precision and the product of the
two first differences is nonzero. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}
variable {I J : Fin m}

theorem Touch.rev (h : Touch r x y i) : Touch r y x i :=
  ⟨h.right,h.left,h.low,h.high,h.close.symm,by rw [← neg_sub,coeff_neg,neg_ne_zero];exact h.hit⟩

theorem Touch.peak (h : Touch r x y i) (tr : Trail q false r) :
    Plot.Peak (r.L y-r.L x) i ((r.slope y-r.slope x).coeff i) :=
  ⟨h.L_close tr,h.L_head tr,h.hit⟩

theorem Touch.at_reference (h' : Touch r x y i) (tr : Trail q false r)
    (hb : LocalBudget a r.b e) (he : e ≤ r.geo)
    (hs : r.corrected e y = r.corrected e x) (hz : z ∈ l+h) :
    Close (i+e) (r.B e y-r.B e x)
      ((r.L y-r.L x)*r.corrected e x + r.L z*(r.defect e x-r.defect e y)) := by
  have hh := (h'.B_relation tr hb hs).mono
    (show i+e ≤ r.d+e by have := h'.high;omega)
  rw [hs] at hh
  apply hh.trans
  apply Close.add
  · rw [Close,mul_sub,sub_right_comm,sub_self,zero_sub,dvd_neg,pow_add]
    refine mul_dvd_mul (h'.L_close tr) ?_
    rw [Record.defect]
    split
    · exact dvd_mul_left _ _
    exact dvd_zero _
  rw [Close,← sub_mul,add_comm,pow_add]
  exact mul_dvd_mul ((r.current tr.prior h'.left hz).product.mono he) (h'.defect_close tr)

theorem defect_fold (htr : Trail q false r) {x' y' : RTree}
    (h₁ : Touch r x y i) (h₂ : Touch r x' y' i)
    (hh : Close (i+σ+1) (r.L y-r.L x) (r.L y'-r.L x')) :
    r.defect e x-r.defect e y = r.defect e x'-r.defect e y' := by
  have ht := h₁.low
  have he := hh.coeff (show r.geo < i+σ+1 by omega)
  rw [Record.L,Record.L,Record.L,Record.L,coeff_sub,coeff_sub,
    r.leading htr.prior h₁.right h₁.left,r.leading htr.prior h₂.right h₂.left] at he
  unfold Record.defect
  split
  · rw [← sub_mul,← sub_mul,← map_sub,← map_sub,← neg_sub (r.γ y),← neg_sub (r.γ y'),he]
  rfl

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem clash (hm : Mirror r t e σ X₀ Y₀ I J)
    (hc : Cancel (p₀ I+σ+1) X₀ Y₀ I J r.L) (hi : p₀ I ≤ t.geo) : False := by
  have hσ := hm.width.bound
  have he := g.next.bounded
  have ht := g.touch I
  have ht' := (g.touch J).rev
  have hh : p₀ J = p₀ I := ((ht.peak g.trail).agree (ht'.peak g.trail) hc (by omega)).1
  rw [hh] at ht'
  have hor := defect_fold (e:=e) g.trail ht ht' hc
  have hl := (ht.at_reference g.trail g.cost he (g.rightName I) ht.left).mono
    (show p₀ I+σ+1 ≤ p₀ I+e by omega)
  have hr := (ht'.at_reference g.trail g.cost he (g.rightName J).symm ht.left).mono
    (show p₀ I+σ+1 ≤ p₀ I+e by omega)
  rw [hor] at hl
  rw [g.rightName J] at hr
  have hu := (hl.symm.trans (hm.B.mono (by omega))).trans hr
  rw [Close,add_sub_add_right_eq_sub] at hu
  let A := r.L (Y₀ I)-r.L (X₀ I)
  let B := names r e X₀ I
  let C := names r e X₀ J
  have hv : Close (p₀ I+σ+1) (A*B) (A*C) :=
    Close.trans hu ((Close.symm hc).mul_right _)
  have hz : Plot.Peak (B-C) σ ((B-C).coeff σ) :=
    ⟨hm.width.same _ (g.left_all I) _ (g.left_all J),rfl,by rw [coeff_sub];exact sub_ne_zero.mpr hm.diff⟩
  have hp := (ht.peak g.trail).mul hz
  rw [Close,← mul_sub] at hv
  exact hp.ne (hp.coeff.symm.trans (X_pow_dvd_iff.mp hv _ (Nat.lt_succ_self _)))

end Duo

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem previous_correction (hm : 4 ≤ m) (old : Trail q false t) (hd : t.disjoint)
    (adj : t.Next (r.b-t.b)) : SameAt t (r.b-t.b) X₀ Y₀ := by
  intro he
  by_contra! hn
  have hb := adj.pos
  have hs := (adj.spacing (t:=r) (by omega)).1
  have hv : View r t := ⟨old,hd,by omega,by have := r.geo_lt;omega,fun _ => by omega⟩
  obtain ⟨_,I,J,h⟩ := g.mirror hv hm hn
  have hi : p₀ I ≤ t.geo := by have := (g.touch I).high;omega
  exact g.clash h (g.later_cancel old adj h (fun _ => h.old) hi) hi

theorem current_failure (hm : 4 ≤ m) (hn : ¬SameAt r e X₀ Y₀) :
    ∃ σ I J, Mirror r r e σ X₀ Y₀ I J ∧ p₀ I=r.geo := by
  have hu := g.choice.resolve_right hn
  have hp : ∃ i, r.γ (Y₀ i) ≠ r.γ (X₀ i) := by
    by_contra! h
    exact hn fun _ => h
  obtain ⟨σ,I,J,h⟩ := g.mirror ⟨g.trail,g.apart,le_rfl,le_rfl,fun _ => rfl⟩ hm hp
  exact ⟨σ,I,J,h,hu.2 I⟩

theorem no_initial (hm : 4 ≤ m) (hb : r.b=k) : False := by
  by_cases he : SameAt r e X₀ Y₀
  · exact g.initial hb he
  obtain ⟨_,I,J,h,hi⟩ := g.current_failure hm he
  exact g.clash h (g.initial_cancel hb h hi) hi.le

theorem no_later (hm : 4 ≤ m) (old : Trail q false t) (hd : t.disjoint)
    (adj : t.Next (r.b-t.b)) : False := by
  have hp := g.previous_correction hm old hd adj
  by_cases he : SameAt r e X₀ Y₀
  · exact g.later old adj he hp
  obtain ⟨_,I,J,h,hi⟩ := g.current_failure hm he
  refine g.clash h (g.later_cancel old adj h ?_ hi.le) hi.le
  intro hu
  rw [hp hu,hp hu,sub_self,sub_self]

end Duo

end StanleyM3.Disjoint
