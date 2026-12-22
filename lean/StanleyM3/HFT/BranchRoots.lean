module
public import StanleyM3.HFT.FaceRelation
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

theorem close_mul {b : E} (ht : 1 < w t)
    (ha : w (a-t^p) < w t^p) (hb : w (b-t^q) < w t^q) :
    w (a*b - t^(p+q)) < w t^(p+q) := by
  have he : w b = w t^q := (near_value (hb.trans_eq (map_pow w t _).symm)).trans (map_pow w t _)
  rw [pow_add,pow_add,show a*b-t^p*t^q = (a-t^p)*b+t^p*(b-t^q) by ring]
  apply (w.map_add _ _).trans_lt
  rw [map_mul,map_mul,map_pow,he]
  exact max_lt (mul_lt_mul_of_pos_right ha (pow_pos (zero_lt_one.trans ht) _))
    (mul_lt_mul_of_pos_left hb (pow_pos (zero_lt_one.trans ht) _))

theorem close_monic (hw : Place.Base K w) (ht : 1 < w t) {F : K[X]} (hm : F.Monic)
    (hd : F.natDegree = d) :
    w ((F.map (algebraMap K E)).eval t-t^d) < w t^d := by
  have he := leading hw ht F
  rwa [hm.leadingCoeff,map_one,one_mul,hd,aeval_def,← eval_map] at he

open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

theorem close_child (hw : Place.Base (lower π (j-1)) w) (ht : 1 < w t)
    (hu : w (π (StanleyM3.p j)) < w t^j) (hz : Z.order ≤ j) :
    w ((Z.D.map π).eval t - t^Z.order) < w t^Z.order := by
  rcases hz.eq_or_lt with ho|ho
  · rw [remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C,
      add_sub_right_comm,← coord_back π (low_A j Z)]
    apply (w.map_add _ _).trans_lt
    exact max_lt (close_monic hw ht ((monic_A j Z).map _)
      (((monic_A j Z).natDegree_map _).trans (deg_A j Z))) (by rwa [ho])
  have hl : LowPoly j Z.D := cut_tree (by omega : Z.order ≤ j-1)
  rw [← coord_back π hl]
  exact close_monic hw ht (Z.D_monic.map _) ((Z.D_monic.natDegree_map _).trans Z.D_degree)

theorem close_forest (hw : Place.Base (lower π (j-1)) w) (ht : 1 < w t)
    (hu : w (π (StanleyM3.p j)) < w t^j) (hl : ∀ Z ∈ l, Z.order ≤ j) :
    w (((l.map D).prod.map π).eval t-t^(total l)) < w t^(total l) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [total_cons,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul]
    exact close_mul ht (close_child hw ht hu (hl _ (Multiset.mem_cons_self ..)))
      (ih (fun _ hy => hl _ (Multiset.mem_cons_of_mem hy)))

theorem close_core (hw : Place.Base (lower π (j-1)) w) (ht : 1 < w t)
    (hu : w (π (StanleyM3.p j)) < w t^j) (hx : Short j X₀) (ho : X₀.order = r) :
    w ((X₀.L.map π).eval t-t^r) < w t^r := by
  have he := order_node X₀.children
  rw [node_children,ho,add_comm] at he
  rw [he,L_eq,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_X]
  exact close_mul ht (by simpa using zero_lt_one.trans ht) (close_forest hw ht hu hx)

variable [IsAlgClosed E]

theorem root_from_lead (hsh : Short j X₀) (ho : X₀.order = r)
    (hq : 0 < q) (hs : p < q*j) (hw : Place.Base (lower π (j-1)) w)
    (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    {c₀ : E} (he : a^r = -c₀) (hb : w (π X₀.U - c₀*y^(q*r)) < w y^(q*r)) :
    ∃ t, (X₀.D.map π).IsRoot t ∧ w (t-a*y^q) < w y^q := by
  have hv : w (a*y^q) = w y^q := by rw [map_mul,unit_alg hw ha ha',map_pow,one_mul]
  have ht := (one_lt_pow₀ hy hq.ne').trans_eq hv.symm
  have hu' : w (π (StanleyM3.p j)) < w (a*y^q)^j := by
    rw [hu,map_pow,hv,← pow_mul]
    exact pow_lt_pow_right₀ hy hs
  have hl := close_core hw ht hu' hsh ho
  rw [hv,← pow_mul,mul_pow,he,← pow_mul,neg_mul] at hl
  have h : w ((X₀.D.map π).eval (a*y^q)) < (w y^q)^(X₀.D.map π).natDegree := by
    rw [X₀.D_monic.natDegree_map _,D_degree,ho,← pow_mul,D_eq,Polynomial.map_add,
      Polynomial.map_C,eval_add,eval_C]
    rw [show (X₀.L.map π).eval (a*y^q) + π X₀.U =
      ((X₀.L.map π).eval (a*y^q) - -(c₀*y^(q*r))) + (π X₀.U - c₀*y^(q*r)) by ring]
    exact (w.map_add _ _).trans_lt (max_lt hl hb)
  obtain ⟨t,ht',he'⟩ := near_root (X₀.D_monic.map π) h
  exact ⟨t,ht',by rwa [w.map_sub_swap]⟩

theorem upper_degree (d : Data π r j l m) (hx : X₀ ∈ l+m)
    (hmax : ∀ x ∈ l+m, x.order = r ∧ count j x.children = k)
    (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q) (hs : p < q*j)
    (hw : Place.Base (lower π (j-1)) w) (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    {c₀ : E} (he : a^r = -c₀) (hb : w (π X₀.U - c₀*y^(q*r)) < w y^(q*r)) :
    (minpoly (lower π (j-1)) ((a^p)⁻¹)).natDegree ≤ min (k/q) ((j-1)/p) := by
  have ho := (hmax _ hx).1
  obtain ⟨t,h₀,ht⟩ := root_from_lead (short_of_max d.toSizes hx ho le_rfl)
    ho hq hs hw hy hu ha ha' he hb
  exact upper_of_partner d hx hmax hp hq hco hs hw hy hu ha ha' ht h₀

end StanleyM3.HFT.WeightFace
