module
public import StanleyM3.HFT.TreeCurves
@[expose] public section
noncomputable section
open Polynomial
namespace StanleyM3.HFT.High
open RTree Polynomial Unused Place
variable {r j n : ℕ} {x y z v w v' : RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {s t' : Multiset RTree} {t : E}

theorem maximal_match (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r) (hs : Short j x) (hs' : Short j y)
    (h : WithChild j x z v) (h' : WithChild j y w v') (hne : x ≠ y)
    (hc : ∀ i, j < i → y.L.coeff i = x.L.coeff i)
    (htr : Transcendental (lower π (j-1)) t) (ht : (x.D.map π).IsRoot t)
    (ht' : (y.D.map π).IsRoot t) :
    Match (π (p j)) t j (r-j) (partA π j y - partA π j x)
      (partB π j x v - partB π j y v') := by
  have ex := tree_curve π hs h hx hb
  have ey := tree_curve π hs' h' hy hb
  rw [translated_same hx hy hc] at ey
  rw [← ex,IsRoot.def,curve_eval] at ht
  rw [← ey,IsRoot.def,curve_eval] at ht'
  have he : aeval t (partA π j y - partA π j x) =
      π (p j) * aeval t (partB π j x v - partB π j y v') := by
    rw [map_sub,map_sub]
    linear_combination ht' - ht
  have sx := tree_shape π h hx
  have sy := tree_shape π h' hy
  refine ⟨?_,?_,den_bound sx.mb sy.mb sx.db sy.db sx.hd,?_,he⟩
  · intro h0
    rw [h0,map_zero,mul_zero] at he
    have ha := sub_eq_zero.mp (transcendental_iff_injective.mp htr (he.trans (map_zero _).symm))
    apply hne
    apply same_D hi hj hx hy hs hs'
    rw [← ex,← ey,ha,sub_eq_zero.mp h0]
  · rw [partA,partA,← Polynomial.map_sub]
    exact natDegree_map_le.trans (num_le fun i h => (hc i h).symm)
  · intro hn hd
    rw [leadingCoeff,hn]
    exact constant_sign hi hj hb hx hy hs hs' h h' hd

theorem small_match (hj : j < r) (hy : y.order ≤ j)
    (htr : Transcendental (lower π (j-1)) t) (ht : (y.D.map π).IsRoot t) :
    y.order = j ∧ Match (π (p j)) t j (r-j) (-partA π j y) 1 := by
  rcases hy.eq_or_lt with e|e
  · have hm := (monic_A j y).map (coord π (j-1))
    have hd : (partA π j y).natDegree = j := by
      rw [partA,(monic_A j y).natDegree_map,deg_A,e]
    refine ⟨e,one_ne_zero,by rw [natDegree_neg,hd],by rw [natDegree_one]; omega,?_,?_⟩
    · intro _ _
      rw [leadingCoeff_neg,leadingCoeff_one]
      exact congrArg Neg.neg hm.leadingCoeff
    rw [IsRoot.def,remove_top e,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
      ← coord_back π (low_A j y),eval_map,← aeval_def] at ht
    rw [map_neg,map_one,mul_one]
    exact (eq_neg_of_add_eq_zero_right ht).symm
  · have ha : LowPoly j y.D := cut_tree (by omega : y.order ≤ j-1)
    rw [IsRoot.def,← coord_back π ha,eval_map,← aeval_def] at ht
    exact ((y.D_monic.map (coord π (j-1))).ne_zero
      (transcendental_iff_injective.mp htr (ht.trans (map_zero _).symm))).elim

omit [CharZero E] in
theorem root_partner (d : Data π r j s t') (hx : x ∈ s+t')
    (ht : (x.D.map π).IsRoot t) :
    ∃ y ∈ s+t', x ≠ y ∧ (y.D.map π).IsRoot t := by
  suffices hl : ∀ {a b : Multiset RTree}, Data π r j a b → x ∈ a →
      ∃ y ∈ a+b, x ≠ y ∧ (y.D.map π).IsRoot t by
    rcases Multiset.mem_add.mp hx with h|h
    · exact hl d h
    rw [add_comm]
    exact hl (data_swap d) h
  intro a b hd ha
  have hz : ((b.map D).prod.map π).eval t = 0 := by
    rw [← hd.eq]
    obtain ⟨a',e⟩ := Multiset.exists_cons_of_mem ha
    rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,IsRoot.def.mp ht,zero_mul]
  rw [Polynomial.map_multiset_prod,eval_multiset_prod,Multiset.map_map,Multiset.map_map,
    Multiset.prod_eq_zero_iff] at hz
  obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp hz
  exact ⟨y,Multiset.mem_add.mpr (.inr hy),fun e =>
    Multiset.disjoint_left.mp hd.disj ha (e.symm ▸ hy),he⟩
end StanleyM3.HFT.High
