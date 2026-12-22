module
public import StanleyM3.HFT.CrossWidth
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

structure Frame (π : R →+* E) (r j k : ℕ) (l m : Multiset RTree) : Prop where
  d : Data π r j l m
  sep : Separated r j k l m
  hj : 2*j < r
  hn : ∀ x : RTree, x.order = r → π x.U ≠ 0

def limit (r k : ℕ) := if k = 3 then r/8 else if 4 ≤ k then r/24 else r/6

structure Reverse (K : Type) [Field K] [Algebra K E] (t u : E) (P : K[X][X]) : Prop where
  tr : Transcendental K t
  alg : IsAlgebraic K⟮t⟯ u
  monic : P.Monic
  eqn : P.map (along K t) = revPoly K t u

theorem row_bound {M D b : ℕ} (h : Direction M D k b j) (hr : r = M*b) :
    b ≤ limit r k ∧ (k = 3 → M = 8 ∧ D = 2 ∧ b = limit r k) := by
  unfold limit
  rcases h with ⟨rfl,rfl,rfl,_,_⟩|⟨rfl,rfl,h,_,_⟩|⟨rfl,rfl,h,_,_⟩ <;> split_ifs <;> omega

variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}

omit [IsAlgClosed E] in
theorem Frame.utr (f : Frame π r j k l m) : Transcendental (lower π (j-1)) (π (p j)) :=
  independent_variable f.d.ind f.d.pos f.d.lt

theorem Frame.cap (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    Cap (lower π (j-1)) t (π (p j)) (limit r k) := by
  intro W hw
  by_cases h : W.valuation (π (p j)) ≤ 1
  · exact le_max_of_le_left h
  obtain ⟨M,D,b,Y,c,hb,hr,hd,he,hY,hv,_⟩ :=
    choose_branch f.d f.sep f.hj f.hn hx ht hw (lt_of_not_ge h)
  rw [he,map_pow,hv]
  exact le_max_of_le_right (pow_le_pow_right₀ hY.le (row_bound hd hr).1)

theorem Frame.tr (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    Transcendental (lower π (j-1)) t := by
  obtain ⟨W,hw,hu⟩ := infinity f.utr
  have ht' := ((((scale f.d f.sep f.hn).2 _ _ hw hu x hx).2 t ht).1)
  exact fun ha => ht'.not_ge (trivial_alg hw ha)

theorem Frame.different (f : Frame π r j k l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (hne : x ≠ y) : x.D.map π - y.D.map π ≠ 0 := by
  have ho := only_max f.d f.sep f.hn hx
  have ho' := only_max f.d f.sep f.hn hy
  have hl := low_delta (short_of_max f.d.toSizes hy ho' le_rfl)
    (short_of_max f.d.toSizes hx ho le_rfl) ho' ho f.d.lt (common f.d y hy ho' x hx ho)
  intro he
  rw [← Polynomial.map_sub] at he
  have eh := low_equal f.d.ind f.d.lt hl (show LowPoly (j+1) 0 from Polynomial.map_zero _)
    (he.trans (Polynomial.map_zero _).symm)
  exact hne (barred_injective (congrArg (Polynomial.map barR) (sub_eq_zero.mp eh)))

open Polynomial.Bivariate
theorem Frame.degree (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) : P.natDegree ≤ k := by
  obtain ⟨y,hy,hne,ht'⟩ := root_partner f.d hx ht
  obtain ⟨F,hF,hk⟩ := width_lift (cross_width f.d f.sep f.hn hx hy ht ht')
  have he : ((swap F).map (along (lower π (j-1)) t)).eval (π (p j)) = 0 := by
    rw [swap_eval,hF,eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self]
  apply le_trans _ hk
  apply natDegree_le_of_dvd (rev_dvd hP.tr hP.monic hP.eqn he)
  intro hz
  have h' : F = 0 := by
    ext i b
    rw [← swap_coeff F,hz]; simp
  rw [h',Polynomial.map_zero] at hF
  exact f.different hx hy hne hF.symm

theorem Frame.poly (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    ∃ P, Reverse (lower π (j-1)) t (π (p j)) P := by
  have ha := exchange (f.tr hx ht) (joint_alg f.d f.sep f.hn hx ht)
  obtain ⟨P,hP,he⟩ := monic_reverse (f.tr hx ht) ha (f.cap hx ht)
  exact ⟨P,f.tr hx ht,ha,hP,he⟩

end StanleyM3.HFT.Low
