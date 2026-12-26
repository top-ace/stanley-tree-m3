module
public import StanleyM3.Triangle.System
public import StanleyM3.Disjoint.Change

/-! The two-mark lemma, simultaneously for all pairs of marked variables.
Here the mark of index r is the new one. Larger indices are earlier marks.
Restrictions on the three budgets are expressed by addition, so a negative
budget cannot be mistaken for a zero budget through natural subtraction. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {P : Record q} {strong : Bool} {S : Finset ℕ}

/-- Earlier variables in the frozen set may have smaller indices than
both of the extracted marks. The residual degree is still below r. -/
theorem double_high (hs : ∀ t ∈ S, r ≤ t) (hi : i ∈ S) (hj : j ∈ S)
    (hx : x.order = a) (ha : a < 3*r) :
    double S i j x = ordinaryD i j x := by
  have hf : freeze S (pderiv j (pderiv i x.Q)) = pderiv j (pderiv i x.Q) :=
    freeze_low hs ((pd_bound (pd_bound ((bounds x).1.trans_eq hx) i) j).trans_lt
      (by have := hs _ hi; have := hs _ hj; omega))
  unfold double
  split
  · rename_i he
    subst j
    apply mul_left_cancel₀ (two_ne_zero (α := Series))
    rw [ordinary_repeat,← map_ofNat geom 2,← map_mul,← map_ofNat (freeze S) 2,
      ← map_mul,second_coeff,freeze_subst hi,hf]
    rfl
  rename_i he
  rw [ordinary_distinct he,single_coeff,single_coeff,freeze_subst hj,subst_deriv (Ne.symm he),
    freeze_subst hi,hf]
  rfl

/-- A strict excess excludes even the constant term, whereas equality
allows precisely that term. -/
theorem double_budget (hs : ∀ t ∈ S, r ≤ t ∧ t ≤ a) (hi : i ∈ S) (hj : j ∈ S)
    (hx : x.order = a) (ha : a < 3*r) :
    (a < i+j → double S i j x = 0) ∧
    ∀ n, a < i+j+n → (double S i j x).coeff n = 0 := by
  rw [double_high (fun t ht => (hs t ht).1) hi hj hx ha]
  have hz (h : a < i+j) : ordinaryD i j x = 0 := by
    rw [ordinaryD, Disjoint.mix, quadratic_zero hx h (hs _ hi).2, map_zero, mul_zero]
  refine ⟨hz,fun n hn => ?_⟩
  rcases lt_or_ge a (i+j) with h|h
  · rw [hz h,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((ordinary_bound hx i j).trans_lt (by omega))

variable (tr : Trail q strong P) (p : Site P r e)
include tr p

theorem Site.double_close (hs : ∀ t ∈ S, r ≤ t ∧ t ≤ a) (hi : i ∈ S) (hj : j ∈ S)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n ≤ e)
    (hc : i = r ∨ j = r → Close n (P.corrected e x) (P.corrected e y)) :
    Close n (double S i j x) (double S i j y) := by
  have hr := p.new
  have := p.room.outer
  have := p.room.inner
  have ht : a < 3*r := by rw [hr]; exact p.room.third
  have hlo (t) (h : t ∈ S) := (hs t h).1
  rcases lt_or_ge a (i+j) with h|h
  · rw [(double_budget hs hi hj (q.maximal _ hx) ht).1 h,
        (double_budget hs hi hj (q.maximal _ hy) ht).1 h]
    exact Close.refl ..
  rw [double_high hlo hi hj (q.maximal _ hx) ht, double_high hlo hi hj (q.maximal _ hy) ht,
    ordinaryD,ordinaryD]
  have := hlo _ hi
  have := hlo _ hj
  have aux (t) (ht : t = i ∨ t = j) :
      Close n (deriv t (Path.lower x P.b)) (deriv t (Path.lower y P.b)) := by
    rcases eq_or_ne t r with hh|hh
    · rw [hh, hr]
      exact corr_local P hy hx hn (hc (by omega))
    rw [p.older_local tr (by omega : r < t) (by omega) hx hy]
    exact Close.refl ..
  exact (twohigh_order tr hx hy (by omega) (by omega) (by omega) (by omega)
    (by omega) (hn.trans p.bound) (aux i (.inl rfl)) (aux j (.inr rfl))).mul_left _

theorem Site.double_shared (hs : ∀ t ∈ S, r ≤ t ∧ t ≤ a) (hi : i ∈ S) (hj : j ∈ S)
    (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hc : i = r ∨ j = r → P.corrected e x = P.corrected e y) :
    double S i j x = double S i j y := by
  have he := p.double_close tr hs hi hj hx hy (le_refl e)
    (fun h => by rw [hc h]; exact Close.refl ..)
  have ht : a < 3*r := by rw [p.new]; exact p.room.third
  ext n : 2
  rcases lt_or_ge n e with hn|hn
  · exact he.coeff hn
  have hr := p.room.second
  rw [← p.new] at hr
  have h : a < i+j+n := by have := (hs i hi).1; have := (hs j hj).1; omega
  rw [(double_budget hs hi hj (q.maximal _ hx) ht).2 n h,
    (double_budget hs hi hj (q.maximal _ hy) ht).2 n h]

/-- Two marks and the highest available vertex, for arbitrary m.
For S = {r,r+L}, taking (i,j) = (r,r), (r,r+L), (r+L,r+L)
gives the three residual budgets a−2r, a−2r−L and a−2r−2L.
The coefficient inequalities include all earlier pairs, with any
additional high marks frozen at zero. The contact order τ is that
of the actual geometric omitted-polynomial difference. -/
theorem twohigh (hs : ∀ t ∈ S, r ≤ t ∧ t ≤ a) (hi : i ∈ S) (hj : j ∈ S) :
    (∀ x ∈ l+h, (a < i+j → double S i j x = 0) ∧
      ∀ n, a < i+j+n → (double S i j x).coeff n = 0) ∧
    (r < i → r < j → Common (l+h) (double S i j)) ∧
    (P.Quiet e → Common (l+h) (double S i j)) ∧
    (P.Next e → ∀ x ∈ l+h, ∀ y ∈ l+h,
      (P.new e x = P.new e y → double S i j x = double S i j y) ∧
      (P.new e x ≠ P.new e y →
        ∃ τ, 0 < τ ∧ τ < e-1 ∧
          (geom (P.new e x).P - geom (P.new e y).P).natTrailingDegree = τ ∧
          (geom (P.new e x).P - geom (P.new e y).P).coeff τ ≠ 0 ∧
          X^τ ∣ double S i j x - double S i j y)) := by
  have ht : a < 3*r := by rw [p.new]; exact p.room.third
  refine ⟨fun _ hx => double_budget hs hi hj (q.maximal _ hx) ht, ?_, ?_, ?_⟩
  · intro h₁ h₂ x hx y hy
    exact p.double_shared tr hs hi hj hx hy (by omega)
  · intro hq x hx y hy
    exact p.double_shared tr hs hi hj hx hy
      (fun _ => P.corrected_common tr hq p.bound p.room.inner x hx y hy)
  intro hn x hx y hy
  have hd := hn.corrected_difference tr p.room.outer hx hy
  constructor
  · intro h
    apply p.double_shared tr hs hi hj hx hy
    intro _
    rw [← sub_eq_zero,hd,h,sub_self]
  intro h
  obtain ⟨τ,hτ,hb,hc,htau⟩ := hn.contact_pos tr p.room.outer hy hx
    (mt (hn.label_iff tr p.room.outer hy hx).mp h)
  refine ⟨τ,hτ,hb,?_,?_,p.double_close tr hs hi hj hx hy (by omega) (fun _ => hc)⟩
  · rw [← hd]
    exact order_at hc htau
  rwa [← hd]

end StanleyM3.Triangle
