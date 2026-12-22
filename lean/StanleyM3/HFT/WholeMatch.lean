module
public import StanleyM3.HFT.NaturalValues
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

def Whole (π : R →+* E) (j : ℕ) (t : E) := ∃ z : RTree, z.order = j ∧ (z.D.map π).IsRoot t

def HasWhole (π : R →+* E) (j : ℕ) (x : RTree) :=
  ∃ a : E, (x.D.map π).IsRoot a ∧ Whole π j a

theorem core_large (hw : Place.Base (lower π (j-1)) w) (hs : Short j x) (ht : 1 < w t)
    (hu : w (π (p j)) < w t^j) (hx : (x.D.map π).IsRoot t) :
    w (π (p j))^x.order < w (π x.U)^j := by
  rw [big_value hw hs ht hu hx,pow_right_comm]
  exact pow_lt_pow_left₀ hu zero_le x.order_pos.ne'

variable [IsAlgClosed E]

theorem hasWhole_of_small (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j)))
    (hg : w (π x.U)^j ≤ w (π (p j))^x.order) : HasWhole π j x := by
  obtain ⟨z,hz,he⟩ := h.child hx ho
  obtain ⟨a,ha⟩ := root_exists π z
  obtain ⟨ht,hj⟩ := whole_size hw he ha hu
  have hroot : ∃ t, (x.D.map π).IsRoot t ∧ 1 < w t := by
    by_contra! hb
    have h0 : w (π x.U) ≤ 1 := by
      have heq : (x.D.map π).coeff 0 = π x.U := by simp [D_eq,core_zero]
      rw [← heq]
      exact le_of_not_gt (fun hg => by
        obtain ⟨t,h₀,hl⟩ := large_root (x.D_monic.map π) hg
        exact hl.not_ge (hb t h₀))
    have hval : (x.D.map π).eval a = π x.U := by
      obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
      rw [D_eq,L_eq,hs,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_add,
        Polynomial.map_C,Polynomial.map_mul,Polynomial.map_mul,eval_add,eval_C,eval_mul,
        eval_mul,IsRoot.def.mp ha,zero_mul,mul_zero,zero_add]
    obtain ⟨t,h₀,hnear⟩ := near_root (x.D_monic.map π) (a := a) (w := w) (c := w a)
      (by rw [hval,x.D_monic.natDegree_map,D_degree]
          exact h0.trans_lt (one_lt_pow₀ ht x.order_pos.ne'))
    rw [w.map_sub_eq_of_lt_left ((hb _ h₀).trans_lt ht)] at hnear
    exact lt_irrefl _ hnear
  obtain ⟨t,h₀,ht⟩ := hroot
  obtain ⟨y,_,hy,hy'⟩ := natural_partner d h hx ho hn h₀ hw hu ht
    (le_of_not_gt fun e => hg.not_gt (core_large hw (short_of_max d.toSizes hx ho le_rfl) ht e h₀))
  exact ⟨t,h₀,y,hy,hy'⟩

theorem whole_all (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0) (hh : HasWhole π j x)
    (h₀ : (x.D.map π).IsRoot t) (htr : Transcendental (lower π (j-1)) t) : Whole π j t := by
  obtain ⟨W,hw,ht⟩ := infinity htr
  obtain ⟨a,ha,z,he,hz⟩ := hh
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hu : 1 < W.valuation (π (p j)) := by
    by_contra! hb
    have hab : W.valuation a ≤ 1 := by
      by_contra! hl
      rw [← whole_val hw he hz hl] at hb
      exact (one_lt_pow₀ hl d.pos.ne').not_ge hb
    have hsmall := core_bounded hw hs hab hb
    rw [← gamma_root ha W.valuation,big_value hw hs ht (hb.trans_lt
      (one_lt_pow₀ ht d.pos.ne')) h₀] at hsmall
    exact (one_lt_pow₀ ht x.order_pos.ne').not_ge hsmall
  obtain ⟨y,hy,hy'⟩ := h.child hx ho
  have hg := gamma_drop hw hu hs hy hy' he hz ha
  obtain ⟨z',_,he',hz'⟩ := natural_partner d h hx ho hn h₀ hw hu ht
    (le_of_not_gt fun e => hg.not_gt (core_large hw hs ht e h₀))
  exact ⟨z',he',hz'⟩

theorem has_constant (d : Data π r j l m) (h : Separated r j k l m)
    (hx : x ∈ l+m) (ho : x.order = r) (hn : π x.U ≠ 0) (hh : HasWhole π j x) :
    ∃ a : E, (x.D.map π).IsRoot a ∧ IsAlgebraic (lower π (j-1)) a := by
  obtain ⟨W,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
  obtain ⟨a,ha,z,he,hz⟩ := hh
  obtain ⟨y,hy,hy'⟩ := h.child hx ho
  have hg := gamma_drop hw hu (short_of_max d.toSizes hx ho le_rfl) hy hy' he hz ha
  obtain ⟨_,h₁⟩ := whole_size hw he hz hu
  by_contra! bad
  have hall (t : E) (ht : (x.D.map π).IsRoot t) : W.valuation t = W.valuation a := by
    obtain ⟨z',he',hz'⟩ := whole_all d h hx ho hn ⟨a,ha,z,he,hz⟩ ht (bad t ht)
    exact (pow_left_inj₀ zero_le zero_le d.pos.ne').mp ((whole_size hw he' hz' hu).2.trans h₁.symm)
  have hv := value_zero (x.D_monic.map π) hall
  rw [x.D_monic.natDegree_map,D_degree,← coeff_zero_eq_eval_zero,coeff_map,D_eq,
    coeff_add,core_zero,zero_add,coeff_C_zero] at hv
  rw [hv,pow_right_comm _ x.order,h₁] at hg
  exact lt_irrefl _ hg

end StanleyM3.HFT.Low
