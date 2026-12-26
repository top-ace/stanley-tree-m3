module
public import StanleyM3.M3.Layers

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT

theorem forest_cut (ha : ∀ x ∈ l, x.order ≤ a) : cut a (forest l) = forest l := by
  unfold forest
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro x hx
  change cut a x.Q = x.Q
  rw [Q_eq,map_add,cut_P x (ha _ hx),U,cut_complete (cut_P x (ha _ hx)) (ha _ hx)]

theorem layer_cut (he : cut a F = F) (i : ℕ) : cut a (layer F i) = layer F i := by
  have e := congrArg (fun q : R[X] => q.coeff i) (cut_wt (r:=a) F)
  rw [he] at e
  rw [coeff_map] at e
  exact e.symm

theorem subst_low (he : cut a F = F) (lt : a < b) (A : R) : subst b A F = F := by
  have h : (subst b A).comp (cut a) = cut a := by
    apply MvPolynomial.algHom_ext
    intro i
    change subst b _ (cut a (p i)) = cut a (p i)
    by_cases hi : 1 ≤ i ∧ i ≤ a
    · rw [cut_p hi.1 hi.2,subst_ne _ (by omega)]
    have hz : cut a (p i) = 0 := by simp [cut,p,hi]
    rw [hz,map_zero]
  exact (congrArg (subst b A) he.symm).trans ((DFunLike.congr_fun h F).trans he)

/-- Isolate the unique component larger than all branches. -/
theorem complete_mark (he : cut a F = F) (hi : i < n-a) :
    subst (n-i) 1 (complete n F) - subst (n-i) 0 (complete n F) = layer F i := by
  have hb : a < n-i := by omega
  rw [complete,map_sum,map_sum,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [map_mul,map_mul,subst_at,subst_at,one_mul,zero_mul,sub_zero,
      subst_low (layer_cut he i) hb]
  intro j hj hji
  have : n-j ≠ n-i := by have := Finset.mem_range.mp hj; omega
  rw [map_mul,map_mul,subst_ne _ this,subst_ne _ this,
    subst_low (layer_cut he j) hb,subst_low (layer_cut he j) hb,sub_self]

theorem window (ha : ∀ x ∈ l, x.order ≤ a) (hb : ∀ x ∈ h, x.order ≤ a)
    (he : total l = total h) (hu : (node l).U = (node h).U) :
    Agree (total l + 1 - a) (forest l) (forest h) := by
  rw [U,U,P_node,P_node,order_node,order_node,← he] at hu
  intro i hi
  rw [← complete_mark (forest_cut ha) hi,← complete_mark (forest_cut hb) hi,hu]

structure Pair (a m s : ℕ) (l h u v : Multiset RTree) : Prop where
  pos : 0 < a
  three : 3 ≤ m
  lenL : l.card = m
  lenR : h.card = m
  left : ∀ x ∈ l, x.order = a
  right : ∀ x ∈ h, x.order = a
  smallL : ∀ x ∈ u, x.order < a
  smallR : ∀ x ∈ v, x.order < a
  totL : total u = s
  totR : total v = s
  eqU : (node (l+u)).U = (node (h+v)).U
  diff : l+u ≠ h+v

variable (q : Pair a m s l h u v)
include q

theorem Pair.swap : Pair a m s h l v u :=
  ⟨q.pos,q.three,q.lenR,q.lenL,q.right,q.left,q.smallR,q.smallL,q.totR,q.totL,
    q.eqU.symm,q.diff.symm⟩

theorem Pair.maximal : ∀ x ∈ l+h, x.order = a := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (q.left _) (q.right _)

theorem Pair.upper : ∀ x ∈ l+u, x.order ≤ a := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (fun h => (q.left _ h).le) (fun h => (q.smallL _ h).le)

theorem Pair.size : total (l+u) = m*a+s := by
  rw [total_add,total_equal q.left,q.lenL,q.totL]

theorem Pair.precision : total (l+u) + 1 - a = (m-1)*a+s+1 := by
  have hp := q.three
  rw [q.size,Nat.sub_mul,one_mul]
  have : a ≤ m*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ m by omega)
  omega

theorem Pair.interval :
    Agree ((m-1)*a+s+1) (forest l*forest u) (forest h*forest v) := by
  rw [← q.precision,← forest_add,← forest_add]
  exact window q.upper q.swap.upper (q.size.trans q.swap.size.symm) q.eqU

theorem Pair.distinct : forest l*forest u ≠ forest h*forest v := by
  rw [← forest_add,← forest_add]
  exact fun e => q.diff (forest_injective e)

theorem Pair.cancel (he : u = v) :
    l ≠ h ∧ Agree ((m-1)*a+s+1) (forest l) (forest h) := by
  subst v
  exact ⟨fun e => q.diff (by rw [e]), (q.interval).cancel (forest_start _)⟩

theorem Pair.small_of_eq (he : u = v) : s < a := by
  by_contra! hsa
  obtain ⟨hne,hag⟩ := q.cancel he
  have hlt : total l < (m-1)*a+s+1 := by
    rw [← q.precision,q.size,total_equal q.left,q.lenL]; omega
  have hlt' : total h = total l := by rw [total_equal q.left,total_equal q.right,q.lenL,q.lenR]
  exact hne (forest_injective (hag.eq_of_bound ((forest_bound _).1.trans_lt hlt)
    ((forest_bound _).1.trans_lt (hlt'.trans_lt hlt))))

end StanleyM3.M3
