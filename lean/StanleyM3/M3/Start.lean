module
public import StanleyM3.M3.Columns

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)
open Connected (pderiv_forest)

def Common (l : Multiset RTree) {α : Type} (p : RTree → α) :=
  ∀ x ∈ l, ∀ y ∈ l, p x = p y

def Layers (l : Multiset RTree) (d : ℕ) :=
  ∀ i < d, Common l (fun x => layer x.P i)

def Marked (a : ℕ) (l : Multiset RTree) (d : ℕ) :=
  ∀ i < d, Common l (fun x => pderiv (a-i) x.Q)

structure Prepared (a r : ℕ) (l h u v : Multiset RTree) : Prop where
  small : ∀ x ∈ u+v, x.order ≤ r
  layers : Layers (l+h) (a-r)
  marked : Marked a (l+h) (a-r)

theorem Pair.cross_common (q : Pair a m s l h u v) {α : Type} {f : RTree → α}
    (hc : ∀ x ∈ l, ∀ y ∈ h, f x = f y) : Common (l+h) f := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨y,hy⟩ := q.swap.exists_left
  have hh (z) (hz : z ∈ l+h) : f z = f y := by
    rcases Multiset.mem_add.mp hz with ha|ha
    · exact hc z ha y hy
    exact (hc x hx z ha).symm.trans (hc x hx y hy)
  exact fun z hz w hw => (hh z hz).trans (hh w hw).symm

theorem Layers.cross (hl : Layers (l+h) d) (hx : x ∈ l) (hy : y ∈ h) :
    Agree d x.P y.P :=
  fun i hi => hl i hi _ (Multiset.mem_add.mpr (.inl hx)) _ (Multiset.mem_add.mpr (.inr hy))

theorem Pair.room (q : Pair a m s l h u v) (hl : Layers (l+h) d) :
    m*d ≤ gap l h u v ∧ 2*d < a := by
  obtain ⟨x,hx⟩ := q.exists_left
  have h₀ := q.floor hx (fun _ => hl.cross hx)
  exact ⟨h₀,((Nat.mul_le_mul_right d (show 2 ≤ m from le_trans (by decide) q.three)).trans h₀).trans_lt q.gap_lt⟩

variable (q : Comparison a m s c l h u v)
include q

theorem Comparison.root_pd (he : u ≠ v) (hd : 0 < d) (hc : c < a-d) (hx : x ∈ l) :
    Agree (gap l h u v+1) (pderiv (a-d) (h.map fun y => tailQ y-tailQ x).prod) 0 := by
  have h₁ : ∀ z ∈ x.children, z.order < a-d :=
    fun z hz => (q.child x (by simp [hx]) z hz).trans_lt hc
  have h₂ : ∀ z ∈ v, z.order < a-d :=
    fun z hz => (q.small z (by simp [hz])).trans_lt hc
  have ha : Agree 1 (pderiv (a-d) (-tailQ x)) 0 := by
    rw [map_neg,tail_mark (q.left _ hx) hd (by omega) h₁]
    exact (agree_zero.mpr fun i hi => layer_pure_zero (layer_pure x.P d)
      (show i ≠ d by omega)).vanish_neg
  have he' := eval_derivative q.degree ha (fun _ hj => q.col_gap he hj)
    (fun _ hj => q.col_tangent he hd hc hj)
  rw [mark_eval,delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,
    map_mul,(HFT.forest_low q.smallR).subst_eq,other_product q.right,map_neg,
    pderiv_mul,pderiv_forest h₂,mul_zero,add_zero] at he'
  have h := he'.vanish_neg
  rw [neg_neg] at h
  exact Agree.cancel (H:=forest v) (by rw [zero_mul];exact h) (forest_start _)

theorem Comparison.advance_short (he : u ≠ v) (hd : 0 < d) (hc : c < a-d)
    (hl : Layers (l+h) d) : Common (l+h) (fun x => layer x.P d) := by
  apply q.cross_common
  intro x hx y hy
  have hc' (x) (hx : x ∈ l+h) : ∀ z ∈ x.children, z.order < a-d :=
    fun z hz => (q.child x hx z hz).trans_lt hc
  let b := fun z => if rho x z = d then 1 else 0
  have h := Tangent.product (s:=h) (f:=fun z => tailQ z-tailQ x) (n:=rho x) (b:=b)
    (r:=a-d) (fun z hz => tail_tangent (q.left x hx) (q.right z hz) (q.separate hx hz)
      hd (by omega) (hc' x (by simp [hx])) (hc' z (by simp [hz])) (hl.cross hx hz))
  rw [q.row_sum hx] at h
  have hz := h.zero (q.genuine hx) (q.root_pd he hd hc hx)
  have hh := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => q.separate hx hy (P_injective e.symm)))
  have hg : d ≤ rho x y := (agree_sub.mpr (hl.cross hx hy).symm).le_first hh.ne
  rcases hg.eq_or_lt with e|e
  · obtain ⟨w,ew⟩ := Multiset.exists_cons_of_mem hy
    rw [ew,Multiset.map_cons,Multiset.sum_cons,show b y=1 by simp [b,e]] at hz
    omega
  exact (agree_sub.mp hh.1 d e).symm

theorem Comparison.startH (he : u ≠ v) : Prepared a c l h u v ∧ m*(a-c) ≤ gap l h u v := by
  have hl : Layers (l+h) (a-c) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases e : i = 0
      · subst i; exact fun x _ y _ => by simp [P_zero]
      exact q.advance_short he (by omega) (by omega) (fun j hj => ih j hj (by omega))
  refine ⟨⟨q.small,hl,?_⟩,(q.room hl).1⟩
  intro i hi
  have eq (x) (hx : x ∈ l+h) : pderiv (a-i) x.Q = layer x.P i := by
    have h := q.maximal x hx
    rw [← h] at hi ⊢
    exact Connected.pderiv_Q_short (by omega) fun y hy => (q.child _ hx _ hy).trans_lt (by omega)
  intro x hx y hy
  dsimp only
  rw [eq x hx,eq y hy]
  exact hl i hi x hx y hy

end StanleyM3.M3
