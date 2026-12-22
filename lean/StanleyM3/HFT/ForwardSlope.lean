module
public import StanleyM3.HFT.ReverseSlope
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable {a b c d y' : E} {n : ℕ}

def Steep (w : Valuation E Γ) (t y : E) (n : ℕ) (P : E[X]) : Prop :=
  w (P.eval t-t^n) < w t^n ∧
    w (sec t y (P.eval t) (P.eval y) - (n:E)*t^n) < w t^n

theorem Steep.mul {P Q : E[X]} (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t)
    (hP : Steep w t y' n P) (hQ : Steep w t y' k Q)
    (hPy : w (P.eval y'-y'^n) < w y'^n) : Steep w t y' (n+k) (P*Q) := by
  unfold Steep
  rw [eval_mul,eval_mul,sec_mul]
  refine ⟨close_mul ht hP.1 hQ.1,?_⟩
  have hp := zero_lt_one.trans ht
  have hv (i : ℕ) : w ((i:E)*t^i) ≤ w t^i := by
    rw [map_mul,map_pow]
    exact mul_le_of_le_one_left zero_le (by simpa using hw (i : lower π (j-1)))
  rw [near_value hy] at hPy
  have ha := approx_mul (pow_pos hp _) (pow_pos hp _) (hv _) (map_pow w t k).le hP.2 hQ.1
  have hb := approx_mul (pow_pos hp _) (pow_pos hp _) (map_pow w t n).le (hv _)
    (near_chain hPy (near_pow hy n)) hQ.2
  rw [show ((n+k:ℕ):E)*t^(n+k) = (n:E)*t^n*t^k+t^n*((k:E)*t^k) by
       rw [Nat.cast_add,pow_add]; ring,add_sub_add_comm,pow_add]
  exact (w.map_add _ _).trans_lt (max_lt ha hb)

theorem steep_poly (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    {F : (lower π (j-1))[X]} (hm : F.Monic) (hd : F.natDegree = n) :
    w (sec t y' ((F.map (algebraMap (lower π (j-1)) E)).eval t)
      ((F.map (algebraMap (lower π (j-1)) E)).eval y') - (n:E)*t^n) < w t^n := by
  have h := sec_lead hw ht hy hn hd.le
  rw [show F.coeff n = 1 from hd ▸ hm.coeff_natDegree,map_one,mul_one] at h
  rwa [eval_map_algebraMap,eval_map_algebraMap]

theorem steep_child (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    (hu : w (π (p j)) < w t^j) (hz : z.order ≤ j) :
    Steep w t y' z.order (z.D.map π) := by
  refine ⟨close_child hw ht hu hz,?_⟩
  rcases hz.eq_or_lt with ho|ho
  · rw [remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_add,eval_C,eval_C,
      ← coord_back π (low_A j z),sec,add_sub_add_right_eq_sub]
    exact steep_poly hw ht hy hn ((monic_A j z).map _)
      (((monic_A j z).natDegree_map _).trans (deg_A j z))
  have hl : LowPoly j z.D := cut_tree (by omega : z.order ≤ j-1)
  rw [← coord_back π hl]
  exact steep_poly hw ht hy hn (z.D_monic.map _) ((z.D_monic.natDegree_map _).trans z.D_degree)

theorem steep_forest (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    (hu : w (π (p j)) < w t^j) (hl : ∀ z ∈ l, z.order ≤ j) :
    Steep w t y' (total l) ((l.map D).prod.map π) := by
  induction l using Multiset.induction_on with
  | empty => simp [Steep,sec]
  | cons z l ih =>
    rw [total_cons,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    have hz := hl _ (Multiset.mem_cons_self ..)
    exact Steep.mul hw ht hy (steep_child hw ht hy hn hu hz)
      (ih (fun _ h => hl _ (Multiset.mem_cons_of_mem h)))
      (close_child hw (ht.trans_eq (near_value hy).symm) (by rwa [near_value hy]) hz)

theorem forward_distance (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    (hu : w (π (p j)) < w t^j) (hs : Short j x) (ho : x.order = r)
    (he : (x.D.map π).IsRoot y') :
    w ((x.D.map π).eval t)*w t = w t^r*w (y'-t) := by
  have hp := x.order_pos.trans_eq ho
  have hx : Steep w t y' 1 X := by
    simp [Steep,sec,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn),zero_lt_one.trans ht]
  have h := Steep.mul hw ht hy hx (steep_forest hw ht hy hn hu hs)
    (by simp [zero_lt_one.trans (ht.trans_eq (near_value hy).symm)])
  have hr := order_node x.children
  rw [node_children,ho,add_comm] at hr
  have h₁ := h.2
  rw [← hr,← Polynomial.map_X π,← Polynomial.map_mul,← L_eq] at h₁
  have hv : IsAlgebraic (lower π (j-1)) (r:E) := by
    simpa using (isAlgebraic_algebraMap (A := E) (r:lower π (j-1)))
  have e := sec_value hw ht hn hv (Nat.cast_ne_zero.mpr hp.ne') h₁
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at he
  rw [eq_neg_of_add_eq_zero_left he,← neg_add',w.map_neg,add_comm] at e
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C]
  exact e

end StanleyM3.HFT.Low
