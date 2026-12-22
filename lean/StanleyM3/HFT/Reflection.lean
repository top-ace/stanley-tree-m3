module
public import StanleyM3.HFT.Quadratic
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

open Branch

def Reflected (π : R →+* E) (r j : ℕ) (s t : Multiset RTree) : Prop :=
  ∃ (n : ℕ) (c β γ : lower π (j-1)), r = 2*n ∧ n < j ∧ c ≠ 0 ∧
    ∀ x ∈ s+t, x.order = r ∧ Quad (π (p j)) (π (translated r j x)) c β γ ∧
      ∃ P Q : (lower π (j-1))[X], Two (x.D.map π) (π (p j)) n c P Q

variable [IsAlgClosed E]

theorem tree_factors (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') (ho : x.order = r) :
    ∃ (n : ℕ) (c β γ : lower π (j-1)) (P Q : (lower π (j-1))[X]),
      r = 2*n ∧ n < j ∧ Quad (π (p j)) (π (translated r j x)) c β γ ∧
      Two (x.D.map π) (π (p j)) n c P Q := by
  obtain ⟨z,v,h⟩ := child_exists d hb hx ho (hn x hx ho)
  have e := tree_curve π (short_of_max d.toSizes hx ho le_rfl) h ho hb
  obtain ⟨n,c,P,Q,hr,hj,ht⟩ := two_factors
    (lower_cyclotomic d.ind (Nat.lt_of_le_of_lt (Nat.sub_le j 1) d.lt))
    (tree_shape π h ho) (u := π (p j)) (v := π (translated r j x))
    (fun _ he => root_parameters d hb hn hx ho (e ▸ he))
  obtain ⟨β,γ,hq⟩ := ht.quadratic
  rw [e] at ht
  exact ⟨n,c,β,γ,P,Q,by rwa [Nat.add_sub_of_le d.lt.le] at hr,hj,hq,ht⟩

theorem reflect_family (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (occ : ∃ x ∈ s+t', x.order = r) : Reflected π r j s t' := by
  obtain ⟨x,hx,ho⟩ := occ
  obtain ⟨n,c,β,γ,P,Q,hr,hj,hq,ht⟩ := tree_factors d hb hn hx ho
  refine ⟨n,c,β,γ,hr,hj,ht.nz,?_⟩
  intro y hy
  have he := no_small d hb hn hy
  obtain ⟨m,e,b,g,P',Q',hr',_,hq',ht'⟩ := tree_factors d hb hn hy he
  rw [translated_same ho he (common d x hx ho y hy he)] at hq' ⊢
  rw [show m = n by omega] at ht'
  refine ⟨he,hq,?_⟩
  rcases (hq.unique (independent_variable d.ind d.pos d.lt) hq').1 with he'|he'
  · subst e
    exact ⟨P',Q',ht'⟩
  · subst e
    exact ⟨Q',P',by simpa only [neg_neg] using ht'.flip⟩

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused
/-- The two directions, with a single choice of the leading coefficient
and the quadratic relation for all maximal trees on both sides. -/
theorem reflection {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    Reflected π r j s t := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  exact reflect_family d hb (fun _ => forbid d hb (fun y hy =>
    (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha) b.occurs
end StanleyM3.HFT
