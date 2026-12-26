module
public import StanleyM3.Disjoint.Paired

/-! The earlier marks are all allowed. Off the paired entry the
new contact is strictly less than e, and at the paired entry
every earlier contact is at least the order of the old slope. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}

theorem cover_list (he : univ.val.map X₀ = l) (hx : x ∈ l) : ∃ i, X₀ i = x := by
  rw [← he] at hx
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hx
  exact ⟨i,hi⟩

theorem deriv_B (r : Record q) (hx : x ∈ l+h) (j : ℕ) :
    deriv (a-(r.b+j)) x = r.B j x := by
  rw [Record.B,markAt,E,q.maximal _ hx]; rfl

theorem Record.Next.before_B (n : r.Next e) (tr : Trail q false r)
    (hb : 2*r.b+e<a) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : j < e) (hd : i ≤ r.d) (hc : Close i (r.L y) (r.L x)) :
    Close i (r.B j y) (r.B j x) := by
  have ht := n.bounded
  have he := r.corrected_common tr (n.earlier j hj) (by omega)
    (by have := n.inner;omega) _ hx _ hy
  have hh : markAt (Path.lower y r.b) j = markAt (Path.lower x r.b) j := by
    simpa [Record.corrected,Record.defect,show j ≠ r.geo by omega] using he.symm
  have h₁ := (r.transfer_geom (e := j) hy (by omega)).mono (show i ≤ _ by omega)
  rw [hh] at h₁
  exact (h₁.trans (hc.mul_right _)).trans
    ((r.transfer_geom (e := j) hx (by omega)).mono (by omega)).symm

def pairCost (r : Record q) (e : ℕ) (x : RTree) (p : ℕ) (y : RTree) :=
  if r.new e y = r.new e x then p else depth (r.label e x) (r.label e y)

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem costs (i j : Fin m) : pairCost r e (X₀ i) (p₀ i) (Y₀ j) =
    (if j=i then p₀ i else 0) + reach (names r e X₀) i j := by
  by_cases he : j=i
  · subst j
    simp [pairCost,g.paired,reach]
  rw [pairCost,ite_eq_right (g.distinct he),ite_eq_right he,zero_add,depth_comm,depth,
    Record.label,Record.label,g.rightName,← curve_sub,curve_order]
  rfl

theorem budget (i : Fin m) : (h.map (pairCost r e (X₀ i) (p₀ i))).sum = w := by
  rw [listed_sum g.right,g.total i]
  simp_rw [g.costs i,sum_add_distrib]
  simp

theorem costs_bound (i j : Fin m) :
    pairCost r e (X₀ i) (p₀ i) (Y₀ j) < k ∧
    ∀ t ∈ r.markBand e,
      Close (pairCost r e (X₀ i) (p₀ i) (Y₀ j)) (deriv t (Y₀ j)) (deriv t (X₀ i)) := by
  have he := g.next.bounded
  have hg := r.geo_lt
  have hk := g.trail.small
  have hb := g.cost.outer
  have hl := g.left_all i
  have hr := g.right_all j
  by_cases hji : j=i
  · subst j
    rw [pairCost,ite_eq_left (g.paired i)]
    have ht := g.touch i
    refine ⟨ht.bound g.trail,fun t h₁ => ?_⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h₁
    rw [deriv_B _ hr,deriv_B _ hl]
    rcases (Nat.le_of_lt_succ (mem_range.mp hn)).eq_or_lt with rfl|hn
    · exact ht.B_close g.trail g.cost (g.rightName _)
    exact g.next.before_B g.trail hb hl hr hn (by have := ht.high; omega) (ht.L_close g.trail)
  rw [g.costs,ite_eq_right hji,zero_add]
  have ht := g.bound i j
  refine ⟨by omega,fun t h₁ => ?_⟩
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h₁
  rw [deriv_B _ hr,deriv_B _ hl]
  rcases (Nat.le_of_lt_succ (mem_range.mp hn)).eq_or_lt with rfl|hn
  · apply ((B_difference g.trail g.cost he hl hr).mono ht.le).dvd
    apply dvd_mul_of_dvd_right
    rw [g.rightName]
    exact (Close.symm (show Close (reach (names r n X₀) i j) (r.corrected n (X₀ i))
      (r.corrected n (X₀ j)) from X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h))
  exact g.next.before_B g.trail hb hl hr hn (by omega)
    ((r.current g.trail.prior hr hl).product.mono (by omega))

theorem moments : Joint l h (w+1) m (geoA 1) (r.markBand e) deriv := by
  let i : Fin m := ⟨0,by have := q.three; omega⟩
  rw [← g.budget i]
  refine geo_margin q (exclusive_band g.half) (g.mem_left i) ?_
  intro y hy
  obtain ⟨j,rfl⟩ := cover_list g.right hy
  exact g.costs_bound i j

end Duo
end StanleyM3.Disjoint
