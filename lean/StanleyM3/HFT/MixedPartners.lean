module
public import StanleyM3.HFT.HalfCompletion
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

def Mixed (K : Type) [Field K] [Algebra K E] (u t : E) (j : ℕ) :=
  ∃ B N : K[X], B.Monic ∧ B.natDegree = j ∧ N.natDegree ≤ j ∧
    u * (u + aeval t B) = -aeval t N ∧ ((rem j B N).natDegree = 0 → rem j B N = 0)

theorem of_plain (hm : B.Monic) (hd : B.natDegree = j) (he : aeval t B = -u) :
    Mixed K u t j :=
  ⟨B,0,hm,hd,by simp,by rw [he]; simp,fun _ => by simp [rem]⟩

theorem of_linear {a : K} (ha : a ≠ 0) (hd : N.natDegree ≤ j)
    (hc : N.coeff j = a) (he : aeval t N = -(algebraMap K E a * u)) :
    Mixed K u t j := by
  have h := natDegree_eq_of_le_of_coeff_ne_zero hd (hc.trans_ne ha)
  have hg : (C a⁻¹*N).natDegree = j := by rw [natDegree_C_mul (inv_ne_zero ha),h]
  apply of_plain _ hg
  · rw [map_mul,aeval_C,map_inv₀,he,mul_neg,inv_mul_cancel_left₀
      ((map_ne_zero_iff _ (algebraMap K E).injective).mpr ha)]
  rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,leadingCoeff,h,hc,inv_mul_cancel₀ ha]

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

def constant (π : R →+* E) (j : ℕ) (x : RTree) :=
  π (translated (2*j) j x) + π (theta j x)*π (p j)

theorem plain_form (π : R →+* E) (ho : x.order = 2*j) (hs : Short j x) (hm : Missing j x) :
    (partA π j x).map (algebraMap (lower π (j-1)) E) + C (constant π j x) = x.D.map π := by
  have := x.order_pos
  rw [partA,coord_back π (low_A _ _),missing_form hs (by omega) (by omega) hm,ho]
  simp only [constant,map_add,map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  ring

theorem theta_low (π : R →+* E) (hs : Short j x) (hm : Missing j x) :
    algebraMap (lower π (j-1)) E (coord π (j-1) (theta j x)) = π (theta j x) := by
  rw [coord_apply,theta,cut_coeff (short_missing hs hm)]

theorem plain_high (π : R →+* E) (hj : 0 < j) (hs : Short j x) (hm : Missing j x) :
    (partA π j x).coeff j = coord π (j-1) (theta j x) := by
  rw [partA,High.A,coeff_map,coeff_map,D_eq,coeff_add,coeff_C,ite_eq_right hj.ne',add_zero]
  change coord _ _ (cut (j-1) _) = _
  rw [cut_coeff (short_missing hs hm)]
  rfl

variable [IsAlgClosed E]
theorem plain_pair (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : Missing j x) (g : Missing j y) (hne : x ≠ y)
    (htr : Transcendental (lower π (j-1)) t)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) :
    Mixed (lower π (j-1)) (π (p j)) t j := by
  let a := coord π (j-1) (theta j y) - coord π (j-1) (theta j x)
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hs' := short_of_max d.toSizes hy ho' le_rfl
  have e : y.D.map π - x.D.map π = (partA π j y-partA π j x).map (algebraMap (lower π (j-1)) E)
      + C (algebraMap (lower π (j-1)) E a * π (p j)) := by
    unfold a
    rw [← plain_form π ho hs h,← plain_form π ho' hs' g,constant,constant,
      translated_same ho ho' (common d x hx ho y hy ho'),map_sub,theta_low π hs' g,theta_low π hs h]
    simp only [Polynomial.map_sub,map_mul,map_add,map_sub]; ring
  have he := congrArg (Polynomial.eval t) e
  rw [eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self,eval_add,eval_C,eval_map_algebraMap] at he
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul,add_zero] at he
    have he' := transcendental_iff_injective.mp htr (he.symm.trans (map_zero _).symm)
    rw [he',Polynomial.map_zero,hz,map_zero,zero_mul,map_zero,zero_add] at e
    exact hne (same_D d.ind d.lt ho ho' hs hs' (sub_eq_zero.mp e).symm)
  apply of_linear ha (num_bound d hx hy ho ho') _ (eq_neg_of_add_eq_zero_left he.symm)
  rw [coeff_sub,plain_high π d.pos hs' g,plain_high π d.pos hs h]

theorem mixed_pair (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (hy : y ∈ l+m) (ho : x.order = 2*j) (ho' : y.order = 2*j)
    (h : Missing j x) (g : WithChild j y Y W)
    (ht : (x.D.map π).IsRoot t) (ht' : (y.D.map π).IsRoot t) :
    Mixed (lower π (j-1)) (π (p j)) t j := by
  have hs := short_of_max d.toSizes hx ho le_rfl
  have hs' := short_of_max d.toSizes hy ho' le_rfl
  let B := slope π j y W-C (coord π (j-1) (theta j x))
  let N := partA π j y-partA π j x
  have hB := bisect_shape π g ho'
  have hm : B.Monic := by
    unfold B
    rw [Monic.def,leadingCoeff_sub_of_degree_lt
      (degree_lt_degree (by rw [natDegree_C,hB.db]; exact d.pos)),hB.mb.leadingCoeff]
  have hd : B.natDegree = j := by unfold B; rw [natDegree_sub_C,hB.db]
  have e : y.D.map π - x.D.map π = mix (π (p j)) B N := by
    unfold B N
    rw [← plain_form π ho hs h,← bisect_curve π g ho' hs',constant,
      translated_same ho ho' (common d x hx ho y hy ho'),curve,mix,
      Polynomial.map_sub,Polynomial.map_C,theta_low π hs h]
    simp only [Polynomial.map_sub,map_mul,map_add,map_pow]; ring
  have hv := congrArg (Polynomial.eval t) e
  rw [eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self,mix,eval_add,eval_mul,eval_add,
    eval_C,eval_map_algebraMap,eval_map_algebraMap] at hv
  refine ⟨B,N,hm,hd,num_bound d hx hy ho ho',eq_neg_of_add_eq_zero_left hv.symm,
    no_constant (independent_variable d.ind d.pos d.lt) d.pos hm hd ?_⟩
  rw [← e,Eliminate.L_sub,Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]

theorem mixed_all (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : Missing j x)
    (htr : Transcendental (lower π (j-1)) t) (ht : (x.D.map π).IsRoot t) :
    Mixed (lower π (j-1)) (π (p j)) t j := by
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  rcases d.split y hy with ⟨ho',_⟩|h'
  · rcases shape y j with g|⟨Y,W,g⟩
    · exact plain_pair d hx hy ho ho' h g hne htr ht ht'
    exact mixed_pair d hx hy ho ho' h g ht ht'
  have hy' := (small_match d.lt h' htr ht').1
  exact of_plain ((monic_A j y).map _) (by rw [(monic_A j y).natDegree_map,deg_A,hy'])
    (whole_root hy' ht')

end StanleyM3.HFT.Half
