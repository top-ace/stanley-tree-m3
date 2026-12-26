module
public import StanleyM3.M3.Genuine

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem true_root (hx : x ∈ l) (ha : x.order = a) :
    subst a (-tailQ x) (forest l) = 0 := by
  obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [forest_cons,map_mul,← mark_eval,marked_Q ha,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul]

theorem other_product (ha : ∀ y ∈ h, y.order = a) (x : RTree) :
    subst a (-tailQ x) (forest h) = (h.map fun y => tailQ y-tailQ x).prod := by
  unfold forest
  rw [map_multiset_prod,Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro y hy
  change subst a _ y.Q = _
  rw [← mark_eval,marked_Q (ha y hy),eval_add,eval_X,eval_C,sub_eq_add_neg,add_comm]

theorem starts_prod {ι : Type} {s : Multiset ι} {f : ι → R} {n : ι → ℕ}
    (h : ∀ i ∈ s, Starts (n i) (f i)) :
    Starts (s.map n).sum (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [starts_zero,layer]
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem starts_cancel (h : Starts e (F*G)) (hg : Starts 0 G) : Starts e F := by
  have hh := starts (left_ne_zero_of_mul h.ne)
  have hv := (hh.mul hg).first_eq.symm.trans h.first_eq
  rw [add_zero] at hv
  rwa [← hv]

def rho (x y : RTree) := first (y.P-x.P)

theorem rho_lt (hx : x.order = a) (hy : y.order = a) (hn : x ≠ y) : rho x y < a := by
  by_contra! hh
  have h := (starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hn (P_injective e.symm)))).1
  exact hn (P_injective ((agree_sub.mp (h.mono hh)).eq_of_bound
    (y.P_degree.trans_eq hy) (x.P_degree.trans_eq hx)).symm)

theorem rho_start (hx : x.order = a) (hy : y.order = a) (hn : x ≠ y) :
    Starts (rho x y) (tailQ y-tailQ x) := by
  have h := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hn (P_injective e.symm)))
  exact h.congr ((((tail_prefix hy).sub (tail_prefix hx)).symm).mono (rho_lt hx hy hn))

variable (q : Pair a m s l h u v)
include q

theorem Pair.genuine (hx : x ∈ l) :
    Starts (gap l h u v) (h.map fun y => tailQ y - tailQ x).prod := by
  rw [← other_product q.right x]
  have ht := (tail_start x).neg
  have hz := true_root hx (q.left x hx)
  by_cases he : u = v
  · have e := (q.mark_next he ht).neg
    rwa [map_sub,hz,zero_sub,neg_neg] at e
  have e := (q.mark_head he ht).neg
  rw [map_sub,map_mul,hz,zero_mul,zero_sub,neg_neg,map_mul,
    (HFT.forest_low q.smallR).subst_eq] at e
  exact starts_cancel e (forest_start _)

theorem Pair.separate (hx : x ∈ l) (hy : y ∈ h) : x ≠ y := by
  rintro rfl
  have hh := q.genuine hx
  obtain ⟨h',e⟩ := Multiset.exists_cons_of_mem hy
  rw [e,Multiset.map_cons,Multiset.prod_cons,sub_self,zero_mul] at hh
  exact hh.ne rfl

theorem Pair.row_sum (hx : x ∈ l) : (h.map (rho x)).sum = gap l h u v := by
  have hρ := starts_prod (s:=h) (f:=fun y => tailQ y-tailQ x) (n:=rho x)
    (fun y hy => rho_start (q.left x hx) (q.right y hy) (q.separate hx hy))
  exact hρ.first_eq.symm.trans (q.genuine hx).first_eq

theorem Pair.column_sum (hy : y ∈ h) : (l.map (rho y)).sum = gap l h u v :=
  (q.swap.row_sum hy).trans q.gap_swap

theorem Pair.exists_left : ∃ x, x ∈ l := by
  apply Multiset.card_pos_iff_exists_mem.mp
  rw [q.lenL]; have := q.three; omega

theorem Pair.floor (hx : x ∈ l) (hp : ∀ y ∈ h, Agree k x.P y.P) :
    m*k ≤ gap l h u v := by
  rw [← q.row_sum hx,← q.lenR]
  have h₀ : ∀ y ∈ h, k ≤ rho x y := fun y hy =>
    (agree_sub.mpr (hp y hy).symm).le_first
      (sub_ne_zero.mpr fun e => q.separate hx hy (P_injective e.symm))
  clear q hp
  induction h using Multiset.induction_on with
  | empty => simp
  | cons y h ih =>
    rw [Multiset.card_cons,Nat.succ_mul,Multiset.map_cons,Multiset.sum_cons,add_comm]
    exact Nat.add_le_add (h₀ y (by simp)) (ih fun z hz => h₀ z (by simp [hz]))

theorem Pair.terminal (hp : ∀ x ∈ l, ∀ y ∈ h, Agree k x.P y.P) : m*k < a := by
  obtain ⟨x,hx⟩ := q.exists_left
  exact (q.floor hx (hp x hx)).trans_lt q.gap_lt

theorem Pair.failure : ∃ x ∈ l, ∃ y ∈ h, ∃ k ≤ (a-1)/m,
    layer x.P k ≠ layer y.P k := by
  by_contra! hh
  have hm := q.three
  have e := q.terminal (k:=(a-1)/m+1) (fun x hx y hy i hi => hh x hx y hy i (by omega))
  have : (a-1)/m+1 ≤ (a-1)/m := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; omega)
  omega

end StanleyM3.M3
