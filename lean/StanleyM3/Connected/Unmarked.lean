module
public import StanleyM3.Connected.JetBranch
public import StanleyM3.M3.Recurrence

/-! The unmarked substitution. Evaluating an ordinary genuine root and
then applying ξ leads to the same differences as shifting p_a first.
The weight intervals force every column to start at the row order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e i j : ℕ} {l h u v : Multiset RTree} {x y : RTree}

theorem product_at (q : Pair a m s l h u v) (hx : x ∈ l)
    {b : Multiset RTree} (hb : ∀ z ∈ b, z ∈ h) :
    At (xi (crossProduct x b)) (rowOrder x b) (rowProduct x b) := by
  induction b using Multiset.induction_on with
  | empty =>
    simp [crossProduct,rowOrder,rowProduct]
    exact ⟨by simp,by simp⟩
  | cons z b ih =>
    have ht := (cross_at q hx (hb z (by simp))).mul
      (ih (fun w hw => hb w (Multiset.mem_cons_of_mem hw)))
    simpa only [crossProduct,rowOrder,rowProduct,Multiset.map_cons,Multiset.prod_cons,
      Multiset.sum_cons,map_mul] using ht

theorem row_nonzero (q : Pair a m s l h u v) (hx : x ∈ l) :
    rowProduct x h ≠ 0 := by
  rw [rowProduct,Ne,Multiset.prod_eq_zero_iff]
  intro he
  obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp he
  exact (cross_first q hx hz).hit he

theorem row_degree (q : Pair a m s l h u v) (hx : x ∈ l) :
    (rowProduct x h).natDegree = rowDegree x h := by
  have hn := row_nonzero q hx
  rw [rowProduct,Ne,Multiset.prod_eq_zero_iff] at hn
  rw [rowProduct,natDegree_multiset_prod _ hn,Multiset.map_map]
  rfl

theorem row_positive (q : Pair a m s l h u v) (hx : x ∈ l) :
    0 < rowOrder x h := by
  obtain ⟨z,hz⟩ := q.swap.exists_left
  have he := cross_positive q hx hz
  obtain ⟨t,et⟩ := Multiset.exists_cons_of_mem hz
  rw [rowOrder,et,Multiset.map_cons,Multiset.sum_cons]
  exact Nat.add_pos_left he _

theorem row_degree_gt (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) : a-r < rowDegree x h := by
  obtain ⟨z,hz⟩ := q.swap.exists_left
  have he := (cross_size q hp hx hz).1
  obtain ⟨t,et⟩ := Multiset.exists_cons_of_mem hz
  rw [rowDegree,et,Multiset.map_cons,Multiset.sum_cons]
  exact he.trans_le (Nat.le_add_right ..)

theorem delta_root (q : Pair a m s l h u v) (hx : x ∈ l) :
    subst a (-tailQ x) (delta l h u v) = -(crossProduct x h * forest v) := by
  rw [delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,
    map_mul,(HFT.forest_low q.smallR).subst_eq,other_product q.right]
  rfl

theorem delta_sum (q : Pair a m s l h u v) (A : R) :
    subst a A (delta l h u v) = ∑ j ∈ Finset.range (m+1), col a l h u v j * A^j := by
  rw [← mark_eval,eval_eq_sum_range' (Nat.lt_succ_of_le q.degree)]
  rfl

theorem unmarked_first (q : Pair a m s l h u v) (hx : x ∈ l) (r e : ℕ) :
    RowsLow a m r e 0 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r e 0 (rowOrder x h) l h u v) = -rowProduct x h := by
  apply along_first q (xi_root_zero x)
  have he : along a m r e 0 l h u v (-tailQ x) =
      xi (subst a (-tailQ x) (delta l h u v)) := by
    simp only [along,delta_sum q,map_sum,map_mul,J_zero]
  rw [he,delta_root q hx,map_neg,map_mul]
  simpa only [Nat.add_zero,xi_forest_zero,mul_one] using
    ((product_at q hx (b := h) fun _ hz => hz).mul (At.zero (xi (forest v)))).neg

theorem unmarked_top_low (q : Pair a m s l h u v) (hx : x ∈ l) :
    X^(rowOrder x h) ∣ xi (forest u-forest v) := by
  have ht := (unmarked_first q hx 0 0).1 m le_rfl
  rwa [J_zero,q.col_top] at ht

theorem prepared_bound (q : Pair a m s l h u v) (hp : Prepared a r l h u v) :
    (K l h u v).natDegree < r :=
  degree_lt_prepared q.maximal (q.lenL.trans q.lenR.symm) hp.small hp.layers hp.marked
    q.eqU q.node_ne

/-- No hypotheses on κ or the individual geometric differences are needed
once the column weight bounds have been established. -/
theorem row_degree_le (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hy : y ∈ u) (hyo : y.order = r) (hx : x ∈ l) : rowDegree x h ≤ s := by
  rw [← q.totL]
  exact two_roots hy hyo (hyo.symm.trans_lt (q.smallL y hy)) hx (q.left x hx) q.right q.smallR
    (q.totL.trans q.totR.symm) q.node_ne (prepared_bound q hp)
    (unmarked_top_low q hx) (ell := crossIndex x) rfl (fun _ hz => cross_first q hx hz)

end StanleyM3.Connected

