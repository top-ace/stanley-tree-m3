module
public import StanleyM3.HFT.TreeMatches
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

theorem whole_root (ho : x.order = j) (ht : (x.D.map π).IsRoot t) :
    aeval t (partA π j x) = -π (p j) := by
  rw [IsRoot.def,remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
    ← coord_back π (low_A j x),eval_map,← aeval_def] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem smaller_same (hi : Independent π r) (hj : j < r) (ho : x.order = j) (hy : y.order ≤ j)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) : x = y := by
  have hx := whole_root ho ht
  have htr : Transcendental (lower π (j-1)) t := by
    intro ha
    have e := (algebraic_eval ha (partA π j x)).neg
    rw [hx,neg_neg] at e
    exact independent_variable hi (ho ▸ x.order_pos) hj e
  have he := (small_match hj hy htr ht').1
  have hh := transcendental_iff_injective.mp htr (hx.trans (whole_root he ht').symm)
  have ha := congrArg (Polynomial.map (algebraMap (lower π (j-1)) E)) hh
  rw [partA,partA,coord_back π (low_A _ _),coord_back π (low_A _ _)] at ha
  apply barred_injective
  apply congrArg (Polynomial.map barR)
  apply low_equal hi hj (low_whole ho) (low_whole he)
  rw [remove_top ho,remove_top he,Polynomial.map_add,Polynomial.map_add,ha]

theorem smaller_unique (hi : Independent π r) (hj : j < r)
    (hx : x.order ≤ j) (hy : y.order ≤ j)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) : x = y := by
  rcases le_total y.order x.order with h|h
  · exact smaller_same hi (hx.trans_lt hj) rfl h ht ht'
  exact (smaller_same hi (hy.trans_lt hj) rfl h ht' ht).symm

variable [IsAlgClosed E]

theorem child_exists (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (hn : NonAffine π r j x) :
    ∃ z v, WithChild j x z v := by
  obtain ⟨z,hz,he⟩ := child_required d hb hx ho hn
  exact (shape x j).resolve_left fun hm => hm z hz he

theorem all_matches (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') (ho : x.order = r) (h : WithChild j x z v)
    (ht : (x.D.map π).IsRoot t) :
    ∃ N Q : (lower π (j-1))[X], Match (π (p j)) t j (r-j) N Q := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have htr := trans_root (hn x hx ho) ((tree_curve π hs h ho hb).symm ▸ ht :
    (curve (partA π j x) (partB π j x v) (π (p j)) (π (translated r j x))).IsRoot t)
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,hs'⟩|he
  · obtain ⟨w,v',h'⟩ := child_exists d hb hy he (hn y hy he)
    exact ⟨_,_,maximal_match d.ind d.lt hb ho he hs hs' h h' hne
      (common d x hx ho y hy he) htr ht ht'⟩
  exact ⟨_,_,(small_match d.lt he htr ht').2⟩

theorem root_parameters (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') (ho : x.order = r) (ht : (x.D.map π).IsRoot t) :
    Transcendental (lower π (j-1)) t ∧
    ∃ R : (lower π (j-1))[X], 0 < R.natDegree ∧ R.natDegree < j ∧ aeval t R = π (p j) := by
  obtain ⟨z,v,h⟩ := child_exists d hb hx ho (hn x hx ho)
  have e := tree_curve π (short_of_max d.toSizes hx ho le_rfl) h ho hb
  rw [← e] at ht
  have hu := independent_variable d.ind d.pos d.lt
  obtain ⟨R,hr,hj,he,_⟩ := parameters (tree_shape π h ho) hu (hn x hx ho)
    (fun _ hh => all_matches d hb hn hx ho h (e ▸ hh)) t ht
  exact ⟨trans_root (hn x hx ho) ht,R,hr,hj,he⟩

theorem no_small (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y ∈ s+t', y.order = r → NonAffine π r j y)
    (hx : x ∈ s+t') : x.order = r := by
  rcases d.split x hx with ⟨ho,_⟩|ho
  · exact ho
  have hp : (x.D.map π).degree ≠ 0 := by
    rw [degree_eq_natDegree (x.D_monic.map π).ne_zero,x.D_monic.natDegree_map,D_degree]
    exact_mod_cast x.order_pos.ne'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hp
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨he,_⟩|he
  · obtain ⟨htr,R,_,hj,hR⟩ := root_parameters d hb hn hy he ht'
    have ex := (small_match d.lt ho htr ht).1
    have heq : R = -partA π j x := transcendental_iff_injective.mp htr (by
      rw [map_neg,whole_root ex ht,neg_neg,hR])
    rw [heq,natDegree_neg,partA,(monic_A _ _).natDegree_map,deg_A,ex] at hj
    exact (lt_irrefl _ hj).elim
  exact (hne (smaller_unique d.ind d.lt ho he ht ht')).elim

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused
theorem bag_parameters {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    ∀ x ∈ s+t, x.order = r ∧ ∀ z, (x.D.map π).IsRoot z →
      Transcendental (lower π (j-1)) z ∧ ∃ R : (lower π (j-1))[X],
        0 < R.natDegree ∧ R.natDegree < j ∧ aeval z R = π (p j) := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  have hn (x : RTree) := forbid (x := x) d hb (fun y hy =>
    (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha
  intro _ _ _ x hx
  have ho := no_small d hb hn hx
  exact ⟨ho,fun _ ht => root_parameters d hb hn hx ho ht⟩

end StanleyM3.HFT
