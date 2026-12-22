module
public import StanleyM3.HFT.HalfParameters
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem affine_value (hw : Place.Base K w) (hu : 1 < w u)
    {a b : E} (ha : IsAlgebraic K a) (hb : IsAlgebraic K b) :
    w (a*u+b) ≤ w u := by
  apply (w.map_add _ _).trans
  rw [map_mul]
  exact max_le (mul_le_of_le_one_left zero_le (trivial_alg hw ha)) ((trivial_alg hw hb).trans hu.le)

theorem whole_factor (htr : Transcendental K t)
    {a b : E} (ha : IsAlgebraic K a) (hb : IsAlgebraic K b) (hv : v = a*u+b)
    (ht : (curve A B u v).IsRoot t) (hp : aeval t P = -u) :
    curve A B u v = (B.map (algebraMap K E)+C a) * (P.map (algebraMap K E)+C u) := by
  let H := algebraicClosure K E
  let l : H := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  let m : H := ⟨b,mem_algebraicClosure_iff.mpr hb⟩
  let φ := algebraMap K H
  have ht' := root_equation ht
  have e : A.map φ+C m = (B.map φ+C l)*P.map φ := by
    apply transcendental_iff_injective.mp (htr.extendScalars H)
    unfold φ
    simp only [map_add,map_mul,aeval_C,aeval_map_algebraMap,IntermediateField.algebraMap_apply,
      show m.val = b from rfl,show l.val = a from rfl,hp]
    linear_combination ht' - hv
  have he := congrArg (Polynomial.map (algebraMap H E)) e
  unfold φ at he
  simp only [Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq,IntermediateField.algebraMap_apply,show m.val = b from rfl,
    show l.val = a from rfl] at he
  rw [curve,hv,map_add,map_mul]
  linear_combination he

theorem match_too_small (hw : Place.Base K w) (hs : Shape A B j j)
    (ht : (curve A B u v).IsRoot t) (hl : 1 < w t) (hv : w v ≤ w u^2)
    (hm : Match u t j j N Q) (hp : 0 < Q.natDegree) : False := by
  have he : w (aeval t N) < w t ^ (j + Q.natDegree) := by
    by_cases hn : N = 0
    · rw [hn,map_zero,map_zero]; exact pow_pos (zero_lt_one.trans hl) _
    rw [hw.large hl hn]
    exact pow_lt_pow_right₀ hl (hm.num_le.trans_lt (Nat.lt_add_of_pos_right hp))
  rw [hm.eqn,map_mul,hw.large hl hm.den,pow_add] at he
  have hu := lt_of_mul_lt_mul_right he zero_le
  rw [hs.growth hw ht hl hu,← two_mul,Nat.mul_comm,pow_mul] at hv
  exact hv.not_gt ((pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mpr hu)

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

variable [IsAlgClosed E]

theorem half_large (d : Data π (2*j) j l m) (hx : x ∈ l+m) (ho : x.order = 2*j)
    (h : WithChild j x Z V) :
    ∃ (w : ValuationSubring E) (t : E), Place.Base (lower π (j-1)) w.valuation ∧
      1 < w.valuation (π (p j)) ∧ 1 < w.valuation t ∧
      (x.D.map π).IsRoot t ∧ Transcendental (lower π (j-1)) t := by
  obtain ⟨w,hw,hu⟩ := infinity (independent_variable d.ind d.pos d.lt)
  have e := bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)
  have hs := bisect_shape π h ho
  obtain ⟨t,ht,hl⟩ := large_root (hs.monic _ _).1
    (hs.coeff_large hw hu (π (translated (2*j) j x) + π (p j)^2))
  exact ⟨w,t,hw,hu,hl,e ▸ ht,fun ha => hl.not_ge (trivial_alg hw ha)⟩

theorem all_no_line (d : Data π (2*j) j l m) (hall : Every j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (hn : π x.U ≠ 0) : NoLine π j x := by
  intro a b ha hb he
  obtain ⟨Z,V,h⟩ := hall x hx ho
  have e := bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)
  have hs := bisect_shape π h ho
  obtain ⟨w,t,hw,hu,hl,ht,htr⟩ := half_large d hx ho h
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  have ht₁ := ht
  rw [← e] at ht₁
  rcases d.split y hy with ⟨ho',_⟩|h₁
  · obtain ⟨Y,W,g⟩ := hall y hy ho'
    apply match_too_small hw hs ht₁ hl _ (balanced_match d hx hy ho ho' h g hne ht ht')
      (slope_gap d hx hy ho ho' h g hne).1
    rw [he]
    exact (affine_value hw hu ha hb).trans (by
      rw [sq]; exact le_mul_of_one_le_right zero_le hu.le)
  have hy' := (small_match d.lt h₁ htr ht').1
  have hh := whole_factor htr ha hb he ht₁ (whole_root hy' ht')
  apply collide_whole (c := π (scalar j x V)+a) d.ind d.lt le_rfl ho hy' h hn
  rw [e,slope_map π x (half_order h ho),partA,coord_back π (low_A _ _)] at hh
  rw [hh,remove_top hy',Polynomial.map_add,Polynomial.map_C,S,S,map_add,add_assoc]

end StanleyM3.HFT.Half
