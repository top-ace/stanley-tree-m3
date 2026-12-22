module
public import StanleyM3.HFT.UnusedTrees
@[expose] public section
open Polynomial

noncomputable section
namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

variable {s t : Multiset RTree} {x y : RTree}

/-- Only an upper bound j is needed for smaller trees and children. -/
structure Sizes (r j : ℕ) (s t : Multiset RTree) : Prop where
  pos : 0 < j
  lt : j < r
  split : ∀ x ∈ s+t, x.order = r ∧ Short j x ∨ x.order ≤ j

structure Data (π : R →+* E) (r j : ℕ) (s t : Multiset RTree) : Prop extends Sizes r j s t where
  ind : Independent π r
  disj : Disjoint s t
  eq : (s.map D).prod.map π = (t.map D).prod.map π

def Agree (r h : ℕ) (s t : Multiset RTree) : Prop :=
  ∀ x ∈ s+t, x.order = r → ∀ y ∈ s+t, y.order = r →
    ∀ i, h < i → y.L.coeff i = x.L.coeff i

omit [CharZero E] in
theorem data_swap (d : Data π r j s t) : Data π r j t s where
  pos := d.pos
  lt := d.lt
  split := by rw [add_comm]; exact d.split
  ind := d.ind
  disj := d.disj.symm
  eq := d.eq.symm

theorem short_of_max (d : Sizes r j s t) (hx : x ∈ s+t) (ho : x.order = r)
    (hj : j ≤ n) : Short n x := by
  rcases d.split x hx with ⟨_,h⟩|h
  · exact fun z hz => (h z hz).trans hj
  · have := d.lt; omega

variable [IsAlgClosed E]

theorem alg_left (d : Data π r j s t) (hj : j < h) (hr : h ≤ r) (ha : Agree r h s t)
    (hx : x ∈ s) (ho : x.order = r) : IsAlgebraic (lower π (h-1)) (π x.U) := by
  have hx' : x ∈ s+t := Multiset.mem_add.mpr (.inl hx)
  have := d.pos
  have := d.lt
  apply tree_step d.ind (by omega) ho (short_of_max d.toSizes hx' ho (by omega))
    (by omega) hr t
  · intro y hy
    have hy' : y ∈ s+t := Multiset.mem_add.mpr (.inr hy)
    rcases d.split y hy' with ⟨he,_⟩|he
    · exact Or.inl ⟨he,fun e => Multiset.disjoint_left.mp d.disj hx (e ▸ hy),
        short_of_max d.toSizes hy' he (by omega),ha x hx' ho y hy' he⟩
    · exact Or.inr (by omega)
  · rw [← d.eq]
    obtain ⟨s',e⟩ := Multiset.exists_cons_of_mem hx
    rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    exact dvd_mul_right _ _

theorem alg_max (d : Data π r j s t) (hj : j < h) (hr : h ≤ r) (ha : Agree r h s t)
    (hx : x ∈ s+t) (ho : x.order = r) : IsAlgebraic (lower π (h-1)) (π x.U) := by
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact alg_left d hj hr ha hx ho
  · exact alg_left (data_swap d) hj hr (by unfold Agree; rw [add_comm]; exact ha) hx ho

theorem descend_one (d : Data π r j s t) (hj : j < h) (hr : h < r) (ha : Agree r h s t) :
    Agree r (h-1) s t := by
  intro x hx ho y hy he i hi
  by_cases h' : h < i
  · exact ha x hx ho y hy he i h'
  have ei : i = h := by omega
  subst i
  have hsx := short_of_max d.toSizes hx ho (show j ≤ h-1 by omega)
  have hsy := short_of_max d.toSizes hy he (show j ≤ h-1 by omega)
  let c := y.L.coeff h - x.L.coeff h
  let b := y.U - x.U
  let K := lower π (h-1)
  have hb : IsAlgebraic K (π b) := by
    dsimp only [b]
    rw [map_sub]
    exact (alg_max d hj hr.le ha hy he).sub (alg_max d hj hr.le ha hx ho)
  have hc : cut (h-1) c = c := by unfold c; rw [map_sub,cut_coeff hsx,cut_coeff hsy]
  have hs : b = cut (h-1) b + c*p h :=
    split_completion ho he hsx hsy (by omega) hr.le (ha x hx ho y hy he)
  have h0 : π c = 0 := by
    by_contra hn
    have ev : π (p h) =
        algebraMap K E ((coord π (h-1) c)⁻¹) *
          (π b - algebraMap K E (coord π (h-1) b)) := by
      rw [map_inv₀,coord_apply,coord_apply,hc]
      have h1 := congrArg π hs
      rw [map_add,map_mul] at h1
      rw [sub_eq_of_eq_add' h1,inv_mul_cancel_left₀ hn]
    apply independent_variable d.ind (by omega : 1 ≤ h) hr
    rw [ev]
    exact (isAlgebraic_algebraMap _).mul (hb.sub (isAlgebraic_algebraMap _))
  exact sub_eq_zero.mp (d.ind _ (show h-1 < r by omega) c 0 hc (map_zero _)
    (h0.trans (map_zero π).symm))

/-- Downward induction starts strictly below the common monic term. -/
theorem common (d : Data π r j s t) : Agree r j s t := by
  have hbase : Agree r (r-1) s t := by
    intro x _ ho y _ he i hi
    rcases lt_or_eq_of_le (show r ≤ i by omega) with h|h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [L_degree,he]; exact h),
        coeff_eq_zero_of_natDegree_lt (by rw [L_degree,ho]; exact h)]
    · have hx : x.L.natDegree = i := (L_degree _).trans (ho.trans h)
      have hy : y.L.natDegree = i := (L_degree _).trans (he.trans h)
      exact (hy ▸ y.L_monic.coeff_natDegree : y.L.coeff i = 1).trans
        (hx ▸ x.L_monic.coeff_natDegree : x.L.coeff i = 1).symm
  have aux (k : ℕ) (hk : j ≤ r-1-k) : Agree r (r-1-k) s t := by
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have := d.pos
      exact descend_one d (h := r-1-k) (by omega) (by omega) (ih (by omega))
  have := d.lt
  simpa only [show r-1-(r-1-j) = j by omega] using aux (r-1-j) (by omega)

end StanleyM3.HFT.Unused
