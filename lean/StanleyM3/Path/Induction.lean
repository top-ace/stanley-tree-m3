module
public import StanleyM3.Path.FirstMark
public import StanleyM3.M3.Start

/-! Interface to the two centroid lists. The induction assertion uses
all members of their multiset sum, including repeated rooted types. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Path
open RTree M3
open MvPolynomial (pderiv)
open scoped Classical

variable {t l h u v : Multiset RTree} {x y : RTree} {a m s L k j : ℕ}

def CommonUpper (t : Multiset RTree) (L : ℕ) : Prop :=
  ∀ j ≤ L, 0 < j → Common t (fun x => code x j)

/-- The three simultaneous conclusions in the induction assertion of §4. -/
structure Assertion (a : ℕ) (t : Multiset RTree) (L : ℕ) : Prop where
  layers : Layers t (L+1)
  upper : CommonUpper t L
  marks : Marked a t (L+1)

theorem CommonUpper.same (h : CommonUpper t L) (hx : x ∈ t) (hy : y ∈ t)
    (ho : x.order = y.order) : SameThrough x y L :=
  (sameThrough_iff ho).mpr fun i hi hp => h i hi hp x hx y hy

theorem E_eq (ho : x.order = a) (j : ℕ) : E x j = pderiv (a-j) x.Q := by rw [E, ho]

theorem marks_recover (ha : ∀ x ∈ t, x.order = a) (hb : 2*L < a)
    (hm : Marked a t (L+1)) : Assertion a t L := by
  have hs (x : RTree) (hx : x ∈ t) (y : RTree) (hy : y ∈ t) :
      SameThrough x y L ∧ Agree (L+1) x.P y.P := by
    apply (marks_through ((ha x hx).trans (ha y hy).symm) (hb.trans_eq (ha x hx).symm)).mp
    intro j hj
    rw [E_eq (ha x hx), E_eq (ha y hy)]
    exact hm j (by omega) x hx y hy
  exact ⟨fun i hi x hx y hy => (hs x hx y hy).2 i hi,
    fun i hi hp x hx y hy =>
      (sameThrough_iff ((ha x hx).trans (ha y hy).symm)).mp (hs x hx y hy).1 i hi hp, hm⟩

theorem assertion_iff (ha : ∀ x ∈ t, x.order = a) (hb : 2*L < a) :
    Assertion a t L ↔ Marked a t (L+1) :=
  ⟨Assertion.marks, marks_recover ha hb⟩

theorem assertion_zero (ha : ∀ x ∈ t, x.order = a) (hp : 0 < a) : Assertion a t 0 := by
  apply marks_recover ha (by omega)
  intro i hi x hx y hy
  change pderiv (a-i) x.Q = pderiv (a-i) y.Q
  rw [← E_eq (ha x hx), ← E_eq (ha y hy), show i=0 by omega, E_zero, E_zero]

/-- The common convolution matrix is determined by the upper types,
without requiring equality of the omitted layers of the original branches. -/
theorem common_kernel (ha : ∀ x ∈ t, x.order = a) (ht : t ≠ 0)
    (hu : CommonUpper t L) (hb : 2*L < a) :
    ∃ f : ℕ → R, f 0 = 1 ∧ ∀ j ≤ L, (wt (f j)).natDegree ≤ j ∧
      ∀ x ∈ t, f j = K x j ∧ layer (f j) 0 = (if Present x j then 1 else 0) ∧
        pderiv (a-j) x.Q = ∑ i ∈ Finset.range (j+1), f (j-i) * layer x.P i := by
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr ht)
  refine ⟨K z, K_zero _, ?_⟩
  intro j hj
  refine ⟨K_bound _ _, ?_⟩
  intro x hx
  have h := hu.same hz hx ((ha z hz).trans (ha x hx).symm)
  have he : K z j = K x j := h.K_eq hj (by rw [ha z hz]; omega)
  refine ⟨he, by rw [he, K_constant], ?_⟩
  rw [← E_eq (ha x hx), convolution x (by rw [ha x hx]; omega)]
  exact Finset.sum_congr rfl fun i _ => by rw [h.K_eq (show j-i ≤ L by omega)
    (by rw [ha z hz]; omega)]

structure Failure (a : ℕ) (t : Multiset RTree) (k : ℕ) : Prop where
  positive : 0 < k
  half : 2*k < a
  before : Assertion a t (k-1)
  now : ¬ Common t (fun x => pderiv (a-k) x.Q)

theorem Failure.prefix (hf : Failure a t k) : Layers t k := by
  have h := hf.before.layers
  rwa [Nat.sub_add_cancel hf.positive] at h

theorem Failure.common_earlier (hf : Failure a t k) (ha : ∀ x ∈ t, x.order = a) :
    Common t (fun x => earlier x k) := by
  intro x hx y hy
  exact (hf.before.upper.same hx hy ((ha _ hx).trans (ha _ hy).symm)).earlier_eq
    (hf.half.trans_eq (ha _ hx).symm) (fun i hi => hf.prefix i hi x hx y hy)

theorem Failure.gamma (hf : Failure a t k) (ha : ∀ x ∈ t, x.order = a)
    (hu : Common t (fun x => code x k)) : ¬ Common t (fun x => layer x.P k) := by
  intro h
  apply hf.now
  intro x hx y hy
  change pderiv (a-k) x.Q = pderiv (a-k) y.Q
  rw [← E_eq (ha x hx), ← E_eq (ha y hy)]
  exact ((hf.before.upper.same hx hy ((ha _ hx).trans (ha _ hy).symm)).full_mark
    hf.positive (hf.half.trans_eq (ha _ hx).symm)
    (fun i hi => hf.prefix i hi x hx y hy)).mpr ⟨hu x hx y hy, h x hx y hy⟩

theorem Failure.change (hf : Failure a t k) (ha : ∀ x ∈ t, x.order = a) :
    ¬ Common t (fun x => code x k) ∨ ¬ Common t (fun x => layer x.P k) :=
  or_iff_not_imp_left.mpr (fun h => hf.gamma ha (not_not.mp h))

/-- No earlier failure is assumed. The terminal estimate supplies one,
and the leading mark test identifies the first such index. -/
theorem first_failure (q : Pair a m s l h u v) :
    ∃ k, m*k < a ∧ Failure a (l+h) k := by
  obtain ⟨x, hx, y, hy, j, hj, hxy⟩ := q.failure
  have hm := q.three
  have ha := q.pos
  have hjm : m*j < a := by
    have := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp hj
    rw [mul_comm] at this
    omega
  have hb : 2*j < a :=
    (Nat.mul_le_mul_right j (show 2 ≤ m by omega)).trans_lt hjm
  have he : ∃ k, ¬ Common (l+h) (fun x => pderiv (a-k) x.Q) := by
    by_contra! hall
    have h₀ := marks_recover q.maximal hb (fun k _ => hall k)
    exact hxy (h₀.layers j (by omega) x (Multiset.mem_add.mpr (.inl hx))
      y (Multiset.mem_add.mpr (.inr hy)))
  let k := Nat.find he
  have hn : ¬ Common (l+h) (fun x => pderiv (a-k) x.Q) := Nat.find_spec he
  have hp : Marked a (l+h) k :=
    fun i hi => not_not.mp (Nat.find_min he hi)
  have hk : k ≤ j := by
    by_contra! hk
    have h₀ := marks_recover q.maximal hb (fun i hi => hp i (by omega))
    exact hxy (h₀.layers j (by omega) x (Multiset.mem_add.mpr (.inl hx))
      y (Multiset.mem_add.mpr (.inr hy)))
  have hk' : 0 < k := Nat.pos_of_ne_zero fun h0 =>
    hn (by rw [h0]; exact (assertion_zero q.maximal ha).marks 0 (by omega))
  refine ⟨k, (Nat.mul_le_mul_left m hk).trans_lt hjm, hk', by omega, ?_, hn⟩
  apply marks_recover q.maximal (by omega)
  rwa [Nat.sub_add_cancel hk']

end StanleyM3.Path
