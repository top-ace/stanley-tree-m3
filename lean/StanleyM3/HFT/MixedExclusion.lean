module
public import StanleyM3.HFT.MixedDirections
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem exclude_whole (hw : Place.Base K w) (hs : Shape A B j j) (hl : 1 < w t)
    (hv : w v ≤ w u) (ht : (curve A B u (v+u^2)).IsRoot t)
    (hm : P.Monic) (hd : P.natDegree = j) (he : aeval t P = -u) : False := by
  have hu : w u = w t^j := by
    have hh := hw.large hl hm.ne_zero
    rwa [he,w.map_neg,hd] at hh
  have hb : w (u+aeval t B) < w t^j := by
    rw [show u+aeval t B = aeval t (B-P) by rw [map_sub,he]; ring]
    by_cases hn : B-P = 0
    · rw [hn,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans hl) _
    rw [hw.large hl hn]
    exact pow_lt_pow_right₀ hl (den_bound hs.mb hm hs.db hd hs.hj)
  have ha : aeval t A = -(u*(u+aeval t B)+v) := by
    rw [IsRoot.def,curve_eval] at ht
    linear_combination ht
  have h₀ := hw.large hl hs.ma.ne_zero
  rw [ha,w.map_neg,hs.da] at h₀
  apply h₀.not_lt
  apply (w.map_add _ _).trans_lt
  rw [map_mul,hu]
  apply max_lt
  · rw [pow_add]
    exact mul_lt_mul_of_pos_left hb (pow_pos (zero_lt_one.trans hl) _)
  rw [hu] at hv
  exact hv.trans_lt (pow_lt_pow_right₀ hl (Nat.lt_add_of_pos_right hs.hj))

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

variable [IsAlgClosed E]

theorem plain_no_root (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : Missing j x)
    (hw : Place.Base (lower π (j-1)) w) (hl : 1 < w t) (ht : (x.D.map π).IsRoot t) : False := by
  have hh := trivial_alg hw (missing_algebraic d hx ho h)
  rw [← plain_form π ho (short_of_max d.toSizes hx ho le_rfl) h,IsRoot.def,eval_add,
    eval_map_algebraMap,eval_C] at ht
  rw [eq_neg_of_add_eq_zero_right ht,w.map_neg,partA,
    hw.large hl ((monic_A j x).map (coord π (j-1))).ne_zero,
    (monic_A j x).natDegree_map,deg_A] at hh
  exact hh.not_gt (one_lt_pow₀ hl x.order_pos.ne')

theorem coexist (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : WithChild j x Z V)
    (hy : y ∈ l+m) (ho' : y.order = 2*j) (g : Missing j y) : False := by
  obtain ⟨W,t,hw,hu,hl,ht,htr⟩ := half_large d hx ho h
  have hv : W.valuation (π (translated (2*j) j x)) ≤ W.valuation (π (p j)) := by
    have ha := trivial_alg hw (missing_algebraic d hy ho' g)
    have hθ := hw (coord π (j-1) (theta j y))
    rw [theta_low π (short_of_max d.toSizes hy ho' le_rfl) g] at hθ
    rw [translated_same ho' ho (common d y hy ho' x hx ho),
      show π (translated (2*j) j y) = constant π j y - π (theta j y)*π (p j) by
        rw [constant,add_sub_cancel_right]]
    exact W.valuation.map_sub_le (ha.trans hu.le)
      (by rw [map_mul]; exact mul_le_of_le_one_left zero_le hθ)
  have ht₁ := ht
  rw [← bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)] at ht₁
  have hs := bisect_shape π h ho
  obtain ⟨b,hb,hne,hb'⟩ := root_partner d hx ht
  rcases d.split b hb with ⟨hs',_⟩|he
  · rcases shape b j with hm|⟨Y,U,hg⟩
    · exact plain_no_root d hb hs' hm hw hl hb'
    apply match_too_small hw hs ht₁ hl _
      (balanced_match d hx hb ho hs' h hg hne ht hb') (slope_gap d hx hb ho hs' h hg hne).1
    apply (W.valuation.map_add _ _).trans
    rw [map_pow]
    exact max_le (hv.trans (by rw [sq]; exact le_mul_of_one_le_right zero_le hu.le)) le_rfl
  have he' := (small_match d.lt he htr hb').1
  exact exclude_whole hw hs hl hv ht₁ ((monic_A j b).map _)
    (by rw [(monic_A j b).natDegree_map,deg_A,he']) (whole_root he' hb')

theorem with_plain (d : Data π (2*j) j l m)
    (ha : Attained (2*j) j l m)
    (hy : y ∈ l+m) (ho : y.order = 2*j) (g : Missing j y) : False := by
  have plain (b : RTree) (hb : b ∈ l+m) (he : b.order = 2*j) : Missing j b := by
    rcases shape b j with h|⟨Z,V,h⟩
    · exact h
    exact (coexist d hb he h hy ho g).elim
  obtain ⟨x,hx,he⟩ := ha
  rcases he with h|⟨h,Z,hz,he⟩
  · obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
    have hp : (x.D.map π).degree ≠ 0 := by
      rw [degree_eq_natDegree (x.D_monic.map π).ne_zero,x.D_monic.natDegree_map,D_degree]
      exact_mod_cast x.order_pos.ne'
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hp
    have hl : 1 < W.valuation t := by
      by_contra! hn
      have hh := hw.small hn (partA π j x)
      rw [whole_root h ht,W.valuation.map_neg] at hh
      exact hu.not_ge hh
    obtain ⟨b,hb,hne,hb'⟩ := root_partner d hx ht
    rcases d.split b hb with ⟨hs,_⟩|hs
    · exact plain_no_root d hb hs (plain b hb hs) hw hl hb'
    exact hne (smaller_unique d.ind d.lt h.le hs ht hb')
  exact plain x hx h Z hz he

end StanleyM3.HFT.Half
