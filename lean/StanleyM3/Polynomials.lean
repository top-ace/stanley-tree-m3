module
public import StanleyM3.Weight
@[expose] public section
noncomputable section
namespace StanleyM3.RTree
open Polynomial

/-- Compute the order and attachment polynomial in a single tree fold. -/
def attach (s : Multiset (ℕ × R)) : ℕ × R :=
  let n := (s.map Prod.fst).sum + 1
  let a := (s.map Prod.snd).prod
  (n, a + complete n a)

def Q (x : RTree) : R := (fold attach x).2
def forest (s : Multiset RTree) : R := (s.map Q).prod
def P (x : RTree) : R := forest x.children
def U (x : RTree) : R := complete x.order x.P
def D (x : RTree) : R[X] := reflect x.order (wt x.Q)
def L (x : RTree) : R[X] := reflect x.order (wt x.P)

theorem fold_order (x : RTree) : (fold attach x).1 = x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [fold_node, order_node]
    simp only [attach, total, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl ih

theorem P_eq (x : RTree) : x.P = (x.children.map Q).prod := rfl
@[simp] theorem P_node (s : Multiset RTree) : (node s).P = forest s := by simp [P]
@[simp] theorem forest_zero : forest 0 = 1 := by simp [forest]
@[simp] theorem forest_cons (x : RTree) (s : Multiset RTree) :
    forest (x ::ₘ s) = x.Q * forest s := by simp [forest]

theorem Q_eq (x : RTree) : x.Q = x.P + x.U := by
  rw [← node_children x]
  unfold U
  rw [P_node, order_node]
  unfold Q
  rw [fold_node]
  simp only [attach, Multiset.map_map, Function.comp_def, fold_order, total, forest]
  rfl

theorem U_pure (x : RTree) : Pure x.order x.U := complete_pure _ _
theorem wt_Q (x : RTree) : wt x.Q = wt x.P + C x.U * X ^ x.order := by
  rw [Q_eq, map_add, U_pure]

theorem forest_bound_aux (s : Multiset RTree)
    (h : ∀ x ∈ s, (wt x.Q).natDegree ≤ x.order ∧ layer x.Q 0 = 1) :
    (wt (forest s)).natDegree ≤ total s ∧ layer (forest s) 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [layer]
  | @cons x s ih =>
    obtain ⟨h1, h2⟩ := h x (by simp)
    obtain ⟨h3, h4⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [forest_cons, total_cons]
    constructor
    · rw [map_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add h1 h3)
    · unfold layer at *
      simp [map_mul, coeff_mul, h2, h4]

theorem bounds (x : RTree) :
    (wt x.Q).natDegree ≤ x.order ∧ layer x.Q 0 = 1 := by
  induction x using RTree.induction with
  | h s ih =>
    obtain ⟨h1,h2⟩ := forest_bound_aux s ih
    unfold layer at *
    rw [wt_Q, order_node, P_node]
    constructor
    · exact (natDegree_add_le _ _).trans
        (max_le (Nat.le_succ_of_le h1) (natDegree_C_mul_X_pow_le _ _))
    · simp [h2]

theorem forest_bound (s : Multiset RTree) :
    (wt (forest s)).natDegree ≤ total s ∧ layer (forest s) 0 = 1 :=
  forest_bound_aux s (fun x _ => bounds x)

theorem P_degree (x : RTree) : (wt x.P).natDegree < x.order := by
  rw [← node_children x, P_node, order_node]
  exact Nat.lt_succ_of_le (forest_bound _).1

theorem P_zero (x : RTree) : layer x.P 0 = 1 := (forest_bound _).2
theorem Q_ne_zero (x : RTree) : x.Q ≠ 0 := by
  intro h
  have := (bounds x).2
  simp [h, layer] at this

theorem U_top (x : RTree) : ∃ a : R, Below x.order a ∧ x.U = p x.order + a := by
  let f := fun i => p (x.order-i) * layer x.P i
  refine ⟨∑ i ∈ (Finset.range x.order).erase 0, f i, ?_, ?_⟩
  · intro φ hφ
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hne,hlt⟩ := Finset.mem_erase.mp hi
    have ilt := Finset.mem_range.mp hlt
    dsimp only [f]
    rw [map_mul, hφ _ (by omega), layer_below _ ilt φ hφ]
  · change (∑ i ∈ Finset.range x.order, f i) = _
    rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr x.order_pos)]
    simp [f, P_zero]

/-- Monic linear form in the highest variable, with the tail fixed by
every substitution fixing the variables of strictly smaller index. -/
theorem Q_monic_linear (x : RTree) : ∃ a : R, Below x.order a ∧ x.Q = p x.order + a := by
  obtain ⟨a,h,e⟩ := x.U_top
  refine ⟨x.P + a, fun φ hφ => ?_, ?_⟩
  · rw [map_add, below_of_degree x.P_degree φ hφ, h φ hφ]
  · rw [Q_eq, e, add_left_comm]

theorem Q_prime (x : RTree) : Prime x.Q := by
  obtain ⟨a,h,e⟩ := x.Q_monic_linear
  rw [e]
  exact prime_linear h

theorem Q_irreducible (x : RTree) : Irreducible x.Q := x.Q_prime.irreducible

theorem D_eq (x : RTree) : x.D = x.L + C x.U := by
  unfold D L
  rw [wt_Q, reflect_add, reflect_C_mul_X_pow, revAt_le (le_refl _), Nat.sub_self,
    pow_zero, mul_one]

theorem D_coeff (x : RTree) {i : ℕ} (h : i ≤ x.order) :
    x.D.coeff i = layer x.Q (x.order - i) := by
  rw [D, coeff_reflect, revAt_le h]; rfl

theorem D_monic (x : RTree) : x.D.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one x.order
  · exact natDegree_reflect_le.trans (max_le le_rfl (bounds x).1)
  · rw [D_coeff x le_rfl, Nat.sub_self, (bounds x).2]

theorem D_degree (x : RTree) : x.D.natDegree = x.order := by
  refine le_antisymm (natDegree_reflect_le.trans (max_le le_rfl (bounds x).1)) ?_
  by_contra! h
  have he := coeff_eq_zero_of_natDegree_lt h
  rw [D_coeff x le_rfl, Nat.sub_self, (bounds x).2] at he
  exact one_ne_zero he

theorem forest_D (s : Multiset RTree) :
    reflect (total s) (wt (forest s)) = (s.map D).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [reflect_one]
  | @cons x s ih =>
    rw [forest_cons, total_cons, map_mul, reflect_mul _ _ (bounds x).1 (forest_bound s).1,
      ih, Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem L_eq (x : RTree) : x.L = X * (x.children.map D).prod := by
  unfold L P
  have e := order_node x.children
  rw [node_children] at e
  rw [e, Nat.add_comm, ← forest_D]
  simpa [reflect_one] using
    (reflect_mul (1 : R[X]) (wt (forest x.children)) (F := 1) (by simp)
      (forest_bound x.children).1)

theorem L_degree (x : RTree) : x.L.natDegree = x.order := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_reflect_le.trans (max_le le_rfl x.P_degree.le)
  · rw [L, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact ne_of_eq_of_ne x.P_zero one_ne_zero

theorem L_monic (x : RTree) : x.L.Monic := by
  change x.L.coeff x.L.natDegree = 1
  rw [L_degree, L, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  exact x.P_zero

theorem P_congr {S : Type} [CommRing S] (π : R →+* S)
    (graded : ∀ a b, π a = π b → ∀ i, π (layer a i) = π (layer b i))
    {x y : RTree} (he : x.order = y.order) (h : π x.Q = π y.Q) : π x.P = π y.P := by
  have h1 := expand x.P_degree
  have h2 := expand y.P_degree
  rw [h1, h2, he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hh := graded _ _ h i
  simp only [layer, wt_Q, coeff_add, coeff_C_mul_X_pow, he, ite_eq_right hi'.ne, add_zero] at hh
  exact hh

/-- Substitute the root of a highest-variable factor. This pairs high
children over the ground ring and, later, modulo a homogeneous factor. -/
theorem partner {S : Type} [CommRing S] [IsDomain S] (π : R →+* S)
    (nz : ∀ z : RTree, π z.Q ≠ 0)
    {x : RTree} {s t : Multiset RTree} (hx : x ∈ s)
    (bound : ∀ z ∈ t, z.order ≤ x.order)
    (stable : ∀ b, π (subst x.order b (forest s)) = π (subst x.order b (forest t))) :
    ∃ y ∈ t, x.order = y.order ∧ π x.Q = π y.Q := by
  obtain ⟨a,ha,he⟩ := Q_monic_linear x
  let ev := subst x.order (-a)
  have kill : ev x.Q = 0 := by rw [he, map_add, ha.subst_eq, subst_at, neg_add_cancel]
  have zero : π (ev (forest t)) = 0 := by
    rw [← show π (ev (forest s)) = π (ev (forest t)) from stable (-a)]
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [forest_cons, map_mul, kill, zero_mul, map_zero]
  unfold forest at zero
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at zero
  obtain ⟨y,hy,ey⟩ := zero
  change π (ev y.Q) = 0 at ey
  have hy' := bound y hy
  have eq : x.order = y.order := by
    by_contra hne
    have low := below_of_degree ((bounds y).1.trans_lt (lt_of_le_of_ne hy' (Ne.symm hne)))
    rw [show ev y.Q = y.Q from low.subst_eq _] at ey
    exact nz y ey
  refine ⟨y,hy,eq,?_⟩
  obtain ⟨b,hb,eb⟩ := Q_monic_linear y
  rw [← eq] at hb eb
  rw [eb, map_add, show ev b = b from hb.subst_eq _, show ev (p x.order) = -a from subst_at _ _,
    map_add, map_neg] at ey
  rw [he, eb, map_add, map_add, (neg_add_eq_zero.mp ey)]

theorem forest_injective : Function.Injective forest := by
  suffices ∀ n : ℕ, ∀ s t : Multiset RTree, total s + total t < n →
      forest s = forest t → s = t by
    exact fun s t h => this _ s t (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have aux : ∀ s t : Multiset RTree, total s + total t < n+1 → forest s = forest t →
        ∀ x ∈ s, (∀ y ∈ t, y.order ≤ x.order) → s = t := by
      intro s t hn he x hx hmax
      obtain ⟨y,hy,ho,hq⟩ := partner (RingHom.id R) Q_ne_zero hx hmax
        (fun b => congrArg (subst x.order b) he)
      have hp := P_congr (RingHom.id R) (fun a b hab i => congrArg (fun f => layer f i) hab)
        ho hq
      have hs := order_le_total hx
      have ht := order_le_total hy
      have a := order_node x.children
      have b := order_node y.children
      rw [node_children] at a b
      have hc := ih x.children y.children (by omega) hp
      have hxy : x = y := by simpa using congrArg node hc
      subst y
      obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [forest_cons, forest_cons] at he
      rw [total_cons, total_cons] at hn
      have hxpos := order_pos x
      rw [ih s' t' (by omega) (mul_left_cancel₀ (Q_ne_zero x) he)]
    intro s t hn he
    by_cases hz : s + t = 0
    · simp at hz
      exact hz.1.trans hz.2.symm
    obtain ⟨x,hx,hmax⟩ := Multiset.exists_max_image order hz
    rcases Multiset.mem_add.mp hx with hs|ht
    · exact aux s t hn he x hs (fun y h => hmax y (Multiset.mem_add.mpr (.inr h)))
    · exact (aux t s (by omega) he.symm x ht
        (fun y h => hmax y (Multiset.mem_add.mpr (.inl h)))).symm

theorem P_injective : Function.Injective P := by
  intro x y h
  have eq : x.children = y.children := forest_injective h
  simpa using congrArg node eq

theorem Q_injective : Function.Injective Q := by
  intro x y h
  have he : forest (x ::ₘ 0) = forest (y ::ₘ 0) := by rw [forest_cons, forest_cons, h]
  simpa using forest_injective he

end StanleyM3.RTree
