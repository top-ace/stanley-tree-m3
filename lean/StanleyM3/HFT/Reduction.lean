module
public import StanleyM3.Polynomials
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Monad
@[expose] public section
/-! Reduction to two disjoint bags. Calculations before localization take
place in the full polynomial ring, so that contraction of an ideal from
a field of fractions is never assumed. -/
noncomputable section
namespace StanleyM3.HFT
open RTree Polynomial

structure Factor (f : R) (r : ℕ) : Prop where
  irr : Irreducible f
  homogeneous : ∃ d : ℕ, 0 < d ∧ Pure d f
  top : r ∈ f.vars
  indices : ∀ i ∈ f.vars, 1 ≤ i ∧ i ≤ r

variable {f : R} {r : ℕ}

theorem Factor.layer_dvd (hf : Factor f r) {a : R} (h : f ∣ a) (i : ℕ) :
    f ∣ layer a i := by
  obtain ⟨d, _, hd⟩ := hf.homogeneous
  obtain ⟨b, rfl⟩ := h
  rw [mul_comm, layer, map_mul, hd, ← mul_assoc, coeff_mul_X_pow']
  split
  · rw [coeff_mul_C]; exact dvd_mul_left _ _
  · exact dvd_zero _

theorem Factor.not_dvd_Q (hf : Factor f r) (x : RTree) : ¬f ∣ x.Q := by
  intro h
  have he := hf.layer_dvd h 0
  rw [(bounds x).2] at he
  exact hf.irr.not_isUnit (isUnit_of_dvd_one he)

theorem Factor.lower (hf : Factor f r) {a : R} (ha : Below r a) (hd : f ∣ a) :
    a = 0 := by
  by_contra hne
  have hmem : r ∈ a.vars := by
    obtain ⟨b,rfl⟩ := hd
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero,
        MvPolynomial.degreeOf_mul_eq hf.irr.ne_zero (right_ne_zero_of_mul hne)]
    have := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hf.top
    omega
  rw [← ha.subst_eq 0, subst, MvPolynomial.aeval_eq_bind₁] at hmem
  obtain ⟨i,_,hi⟩ := MvPolynomial.mem_vars_bind₁ _ _ hmem
  by_cases h : i = r <;> simp [h, p, Ne.symm] at hi

theorem unchanged {a : R} (g : ℕ → R) (h : ∀ i ∈ a.vars, g i = p i) :
    MvPolynomial.aeval g a = a := by
  calc
    _ = MvPolynomial.aeval p a := by
      rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
      exact MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl
    _ = a := MvPolynomial.aeval_X_left_apply _

theorem Factor.high (hf : Factor f r) {n : ℕ} (hn : r < n) (b : R) :
    subst n b f = f := by
  apply unchanged
  intro i hi
  have := (hf.indices i hi).2
  simp [show i ≠ n by omega]

abbrev ideal (f : R) := Ideal.span ({f} : Set R)
abbrev residue (f : R) := Ideal.Quotient.mk (ideal f)

theorem residue_eq (f a b : R) : residue f a = residue f b ↔ f ∣ a-b :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem residue_zero (f a : R) : residue f a = 0 ↔ f ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem Factor.grading (hf : Factor f r) (a b : R) (h : residue f a = residue f b) (i : ℕ) :
    residue f (layer a i) = residue f (layer b i) := by
  rw [residue_eq] at h ⊢
  simpa only [layer, map_sub, coeff_sub] using hf.layer_dvd h i

theorem Factor.partner (hf : Factor f r) {x : RTree} {s t : Multiset RTree}
    (hx : x ∈ s) (ht : ∀ z ∈ t, z.order ≤ x.order)
    (high : r < x.order) (eq : residue f (forest s) = residue f (forest t)) :
    ∃ y ∈ t, x.order = y.order ∧ residue f x.P = residue f y.P := by
  let _ : (ideal f).IsPrime := (Ideal.span_singleton_prime hf.irr.ne_zero).mpr hf.irr.prime
  have nz : ∀ z : RTree, residue f z.Q ≠ 0 :=
    fun z h => hf.not_dvd_Q z ((residue_zero _ _).mp h)
  have hs : ∀ b, residue f (subst x.order b (forest s)) =
      residue f (subst x.order b (forest t)) := by
    intro b
    rw [residue_eq, ← map_sub]
    have hd := map_dvd (subst x.order b) ((residue_eq _ _ _).mp eq)
    rw [hf.high high] at hd
    exact hd
  obtain ⟨y,hy,ho,hq⟩ := RTree.partner (residue f) nz hx ht hs
  exact ⟨y,hy,ho,P_congr _ hf.grading ho hq⟩

theorem forest_low {s : Multiset RTree} (hs : ∀ x ∈ s, x.order < r) : Below r (forest s) := by
  intro φ hφ
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have h := below_of_degree ((bounds x).1.trans_lt (hs x (by simp)))
    rw [forest_cons, map_mul, h φ hφ, ih (fun y hy => hs y (by simp [hy]))]

structure Reduced (f : R) (r : ℕ) (s t : Multiset RTree) : Prop where
  left_ne : s ≠ 0
  right_ne : t ≠ 0
  disjoint : Disjoint s t
  same : total s = total t
  bound : ∀ x ∈ s + t, x.order ≤ r
  occurs : ∃ x ∈ s + t, x.order = r
  eq : residue f (forest s) = residue f (forest t)

theorem total_pos {s : Multiset RTree} (h : s ≠ 0) : 0 < total s := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero h
  exact x.order_pos.trans_le (order_le_total hx)

/-- Induction on total order unifies deletion of a common factor and
descent to a smaller counterexample under a high child. -/
theorem reduce (hf : Factor f r) (n : ℕ) (s t : Multiset RTree)
    (hn : total s < n) (same : total s = total t) (ne : s ≠ t)
    (eq : residue f (forest s) = residue f (forest t)) :
    ∃ a b, Reduced f r a b := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    by_cases hd : Disjoint s t
    · have ns : s ≠ 0 := by
        intro hs
        have := total_pos (show t ≠ 0 from fun ht => ne (hs.trans ht.symm))
        rw [hs, total_zero] at same
        omega
      have nt : t ≠ 0 := by
        intro ht
        have := total_pos ns
        rw [ht, total_zero] at same
        omega
      obtain ⟨x,hx,hmax⟩ := Multiset.exists_max_image order
        (show s + t ≠ 0 by simp [ns])
      rcases lt_trichotomy x.order r with hl|he|hh
      · have ls := forest_low (s := s) (r := r) fun y hy =>
          (hmax y (Multiset.mem_add.mpr (.inl hy))).trans_lt hl
        have lt := forest_low (s := t) (r := r) fun y hy =>
          (hmax y (Multiset.mem_add.mpr (.inr hy))).trans_lt hl
        have low : Below r (forest s - forest t) :=
          fun φ hφ => by rw [map_sub, ls φ hφ, lt φ hφ]
        exact (ne (forest_injective (sub_eq_zero.mp
          (hf.lower low ((residue_eq _ _ _).mp eq))))).elim
      · exact ⟨s,t,ns,nt,hd,same,fun y hy => (hmax y hy).trans he.le,⟨x,hx,he⟩,eq⟩
      · have down : ∀ (a b : Multiset RTree), x ∈ a → total a < n+1 →
            Disjoint a b → (∀ y ∈ b, y.order ≤ x.order) →
            residue f (forest a) = residue f (forest b) → ∃ u v, Reduced f r u v := by
          intro a b ha hna hab hb heq
          obtain ⟨y,hy,ho,hp⟩ := hf.partner ha hb hh heq
          have hxy : x ≠ y := fun e => Multiset.disjoint_left.mp hab ha (e.symm ▸ hy)
          have hx' := order_node x.children
          have hy' := order_node y.children
          rw [node_children] at hx' hy'
          have := order_le_total ha
          refine ih x.children y.children (by omega) (by omega) ?_ hp
          intro hc
          exact hxy (by simpa using congrArg node hc)
        rcases Multiset.mem_add.mp hx with h|h
        · exact down s t h hn hd (fun y hy => hmax y (Multiset.mem_add.mpr (.inr hy))) eq
        · exact down t s h (by omega) hd.symm
            (fun y hy => hmax y (Multiset.mem_add.mpr (.inl hy))) eq.symm
    · rw [Multiset.disjoint_left] at hd
      push Not at hd
      obtain ⟨x,hs,ht⟩ := hd
      obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem hs
      obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem ht
      rw [total_cons] at hn
      rw [total_cons,total_cons] at same
      rw [forest_cons,forest_cons,map_mul,map_mul] at eq
      have := order_pos x
      let _ : (ideal f).IsPrime := (Ideal.span_singleton_prime hf.irr.ne_zero).mpr hf.irr.prime
      have nz : residue f x.Q ≠ 0 := fun hz => hf.not_dvd_Q x ((residue_zero _ _).mp hz)
      exact ih a b (by omega) (by omega) (fun e => ne (e ▸ rfl)) (mul_left_cancel₀ nz eq)

/-- Send unused indices (including 0) to zero. The image of this map
followed by reduction is precisely the low-variable quotient. -/
def cut (r : ℕ) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i => if 1 ≤ i ∧ i ≤ r then p i else 0

theorem cut_p {i : ℕ} (h : 1 ≤ i) (hi : i ≤ r) : cut r (p i) = p i := by
  simp [cut, p, h, hi]

theorem cut_wt (a : R) : wt (cut r a) = (wt a).map (cut r).toRingHom := by
  induction a using MvPolynomial.induction_on with
  | C q => simp [wt, cut, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add _ _ ha hb => rw [map_add, map_add, map_add, Polynomial.map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, map_mul, Polynomial.map_mul, wt_p,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    change _ * wt (cut r (p i)) = _ * (C (cut r (p i)) * X ^ i)
    by_cases h : 1 ≤ i ∧ i ≤ r
    · rw [cut_p h.1 h.2, wt_p]
    · have hz : cut r (p i) = 0 := by simp [cut,p,h]
      simp [hz]

theorem cut_complete {a : R} {n : ℕ} (h : cut r a = a) (hn : n ≤ r) :
    cut r (complete n a) = complete n a := by
  unfold complete
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have e := congrArg (fun q : R[X] => q.coeff i) (cut_wt (r := r) a)
  rw [h] at e
  rw [coeff_map] at e
  rw [map_mul, cut_p (by omega) (by omega), show cut r (layer a i) = _ from e.symm]
  rfl

theorem cut_P (x : RTree) (hx : x.order ≤ r) : cut r x.P = x.P := by
  induction x using RTree.induction with
  | h s ih =>
    rw [P_eq,children_node]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    have hlt := order_le_total hy
    rw [order_node] at hx
    have le : y.order ≤ r := by omega
    change cut r y.Q = y.Q
    rw [Q_eq, map_add, ih y hy le, U, cut_complete (ih y hy le) le]

abbrev projected (f : R) (r : ℕ) := (residue f).comp (cut r).toRingHom
abbrev Base (f : R) (r : ℕ) := (projected f r).range
abbrev Kf (f : R) (r : ℕ) := FractionRing (Base f r)
def toK (f : R) (r : ℕ) : R →+* Kf f r :=
  (algebraMap (Base f r) (Kf f r)).comp (projected f r).rangeRestrict

theorem Factor.base_domain (hf : Factor f r) : IsDomain (Base f r) := by
  let _ : (ideal f).IsPrime := (Ideal.span_singleton_prime hf.irr.ne_zero).mpr hf.irr.prime
  infer_instance

theorem Factor.isField (hf : Factor f r) : IsField (Kf f r) := by
  let _ := hf.base_domain
  exact Field.toIsField _

theorem Factor.toK_zero (hf : Factor f r) (a : R) :
    toK f r a = 0 ↔ f ∣ cut r a := by
  let _ := hf.base_domain
  change algebraMap (Base f r) (Kf f r) ((projected f r).rangeRestrict a) = 0 ↔ _
  rw [← map_zero (algebraMap (Base f r) (Kf f r)), (IsFractionRing.injective _ _).eq_iff]
  rw [← Subtype.coe_inj, RingHom.coe_rangeRestrict]
  exact residue_zero _ _

theorem Factor.toK_self (hf : Factor f r) : toK f r f = 0 := by
  rw [hf.toK_zero, show cut r f = f from unchanged _ (fun i hi => by
    simp [hf.indices i hi])]

theorem Reduced.D_eq {s t : Multiset RTree} (hd : Reduced f r s t) (hf : Factor f r) :
    ((s.map D).prod).map (toK f r) = ((t.map D).prod).map (toK f r) := by
  rw [← forest_D, ← forest_D, hd.same]
  ext i
  rw [coeff_map, coeff_map, coeff_reflect, coeff_reflect, ← sub_eq_zero, ← map_sub]
  have h := hf.grading _ _ hd.eq (revAt (total t) i)
  obtain ⟨q,hq⟩ := (residue_eq _ _ _).mp h
  unfold layer at hq
  rw [hq,map_mul,hf.toK_self,zero_mul]

theorem U_irreducible (x : RTree) : Irreducible x.U := by
  obtain ⟨a,h,e⟩ := x.U_top
  rw [e]
  exact (prime_linear h).irreducible

structure Bags (f : R) (r : ℕ) (s t : Multiset RTree) : Prop extends Reduced f r s t where
  product : ((s.map D).prod).map (toK f r) = ((t.map D).prod).map (toK f r)
  nonzero : ∀ x : RTree, x.order = r → toK f r x.U ≠ 0

/-- Paper §3, Lemma 'Reduction to two multisets'. -/
theorem bags (hf : Factor f r) {x y : RTree} (hne : x ≠ y)
    (he : x.order = y.order) (hd : f ∣ x.P - y.P)
    (fail : ∀ z : RTree, z.order = r → ¬ Associated f z.U) :
    ∃ s t, Bags f r s t := by
  have hx := order_node x.children
  have hy := order_node y.children
  rw [node_children] at hx hy
  have ne : x.children ≠ y.children := fun e => hne (by simpa using congrArg node e)
  obtain ⟨s,t,h⟩ := reduce hf x.order x.children y.children (by omega) (by omega) ne
    ((residue_eq _ _ _).mpr hd)
  refine ⟨s,t,h,h.D_eq hf,?_⟩
  intro z hz hz0
  rw [hf.toK_zero, U, cut_complete (cut_P z hz.le) hz.le] at hz0
  exact fail z hz (hf.irr.associated_of_dvd (U_irreducible z) hz0)

end StanleyM3.HFT
