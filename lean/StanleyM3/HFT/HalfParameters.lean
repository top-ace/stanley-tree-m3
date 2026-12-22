module
public import StanleyM3.HFT.SlopeGap
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

variable [IsAlgClosed E]

def Every (j : ℕ) (l m : Multiset RTree) :=
  ∀ x ∈ l+m, x.order = 2*j → ∃ Z V, WithChild j x Z V

theorem balanced_match (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : WithChild j x Z V) (g : WithChild j y Y W) (hne : x ≠ y)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) :
    Match (π (p j)) t j j (partA π j y - partA π j x) (slope π j x V-slope π j y W) := by
  rw [← bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl),
    IsRoot.def,curve_eval] at ht
  rw [← bisect_curve π g ho' (short_of_max d.toSizes hy ho' le_rfl),
    translated_same ho ho' (common d x hx ho y hy ho'),IsRoot.def,curve_eval] at ht'
  obtain ⟨hp,hq⟩ := slope_gap d hx hy ho ho' h g hne
  refine ⟨ne_zero_of_natDegree_gt hp,num_bound d hx hy ho ho',hq,fun _ he => (hp.ne' he).elim,?_⟩
  rw [map_sub,map_sub]
  linear_combination ht' - ht

def NoLine (π : R →+* E) (j : ℕ) (x : RTree) :=
  ∀ a b : E, IsAlgebraic (lower π (j-1)) a → IsAlgebraic (lower π (j-1)) b →
    π (translated (2*j) j x) + π (p j)^2 ≠ a * π (p j) + b

theorem all_balanced (d : Data π (2*j) j l m) (hall : Every j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (hn : NoLine π j x) : False := by
  obtain ⟨Z,V,h⟩ := hall x hx ho
  have e := bisect_curve π h ho (short_of_max d.toSizes hx ho le_rfl)
  have hs := bisect_shape π h ho
  have hh : ∀ t, (curve (partA π j x) (slope π j x V) (π (p j))
      (π (translated (2*j) j x) + π (p j)^2)).IsRoot t →
      Parameter (lower π (j-1)) (π (p j)) j t := by
    have hmatches : ∀ t, (x.D.map π).IsRoot t →
        ∃ N Q : (lower π (j-1))[X], Match (π (p j)) t j j N Q := by
      intro t ht
      have ht' := ht
      rw [← e] at ht'
      have htr := trans_root hn ht'
      obtain ⟨y,hy,hne,hy'⟩ := root_partner d hx ht
      rcases d.split y hy with ⟨ho',_⟩|he
      · obtain ⟨Y,W,g⟩ := hall y hy ho'
        exact ⟨_,_,balanced_match d hx hy ho ho' h g hne ht hy'⟩
      obtain ⟨_,hh'⟩ := small_match d.lt he htr hy'
      exact ⟨_,_,by rwa [show 2*j-j = j by omega] at hh'⟩
    intro t ht
    rw [← e] at hmatches
    obtain ⟨P,hp,hl,hv,_⟩ := parameters hs (independent_variable d.ind d.pos d.lt) hn hmatches t ht
    exact ⟨trans_root hn ht,P,hp,hl,hv⟩
  obtain ⟨n,_,_,_,hr,hj,_⟩ := two_factors
    (lower_cyclotomic d.ind ((Nat.sub_le _ _).trans_lt d.lt)) hs hh
  omega
end StanleyM3.HFT.Half
