module
public import StanleyM3.Path.Main
public import StanleyM3.M3.Global

/-! The disjoint alternative at the first failure. We keep its initial
order k separate from the later varying positions. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path
open HFT.High
open scoped Classical

variable {a m s c k b i : ℕ} {l h u v : Multiset RTree} {x y : RTree}

structure Alpha (a m s c k : ℕ) (l h u v : Multiset RTree) : Prop
    extends Comparison a m s c l h u v where
  failure : Failure a (l+h) k
  table : Table (l+h) a
  disjoint : ∀ x ∈ l, ∀ y ∈ h, Path.code x k ≠ Path.code y k

/-- The t-polynomial after the geometric specialization pᵢ ↦ ξtⁱ.
Its coefficients lie in ℚ[ξ]. -/
def geom : R →+* ℚ[X][X] := (mapRingHom barR).comp wt.toRingHom

theorem geom_coeff (F : R) (j : ℕ) : (geom F).coeff j = barR (layer F j) := by
  change ((wt F).map barR).coeff _ = _
  rw [coeff_map]; rfl

theorem geom_p (j : ℕ) : geom (p j) = C X * X^j := by
  change (wt (p j)).map barR = _
  rw [wt_p,Polynomial.map_mul,Polynomial.map_C,bar_p,Polynomial.map_pow,Polynomial.map_X]

def lastSeg (b : ℕ) (x : RTree) := (route x b).getLastD x

theorem lastSeg_eq (hx : Consecutive x i b) (hb : i+b ≤ x.order) :
    route x b = route x i ++ [lastSeg b x] ∧ lower x i = link (lastSeg b x) (lower x b) ∧
    (lastSeg b x).order = b-i ∧ upper x b = plug (route x i) (lastSeg b x) := by
  obtain ⟨w,hr,hl,ho,ht⟩ := segment hx hb
  have he : lastSeg b x = w := by rw [lastSeg,hr,List.getLastD_concat]
  rw [he]
  exact ⟨hr,hl,ho,ht⟩

namespace Alpha
variable (q : Alpha a m s c k l h u v)
include q

theorem swap : Alpha a m s c k h l v u := by
  refine ⟨q.toComparison.swap,by rw [add_comm]; exact q.failure,
    by rw [add_comm]; exact q.table,?_⟩
  exact fun y hy x hx => (q.disjoint _ hx _ hy).symm

theorem positive : 0 < k := q.failure.positive
theorem half : 2*k < a := q.failure.half
theorem narrow : m*k < a := (q.room q.failure.prefix).1.trans_lt q.gap_lt
theorem below (he : u ≠ v) : s < a-k := by
  have hm := q.failure.before.marks
  rw [Nat.sub_add_cancel q.positive] at hm
  exact q.active he q.positive q.failure.prefix hm

theorem common (i : ℕ) (hi : i < k) : Common (l+h) (fun x => layer x.P i) :=
  q.failure.prefix i hi

theorem varying : ¬Common (l+h) (fun x => Path.code x k) := by
  intro he
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨y,hy⟩ := q.swap.exists_left
  exact q.disjoint _ hx _ hy (he _ (by simp [hx]) _ (by simp [hy]))

theorem present (hx : x ∈ l+h) : Present x k := by
  by_contra hn
  have he (y) (hy : y ∈ l+h) : ¬Present y k := by
    rw [show Present y k = Present x k from q.table.present q.maximal q.half y hy x hx]
    exact hn
  exact q.varying fun y hy z hz => by simp [Path.code,he y hy,he z hz]

theorem first_cut : ∃ i, i < k ∧ ∀ x ∈ l+h, Consecutive x i k := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  obtain ⟨i,hi⟩ := previous (q.present hx') q.positive
  exact ⟨i,hi.2.2.1,fun _ hy => q.table.consecutive q.maximal q.half hx' hy hi⟩

theorem first_disjoint (hx : x ∈ l) (hy : y ∈ h) : lastSeg k x ≠ lastSeg k y := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  obtain ⟨i,hi,hc⟩ := q.first_cut
  have hb := q.half
  have he := q.failure.before.upper.same hx' hy' ((q.left _ hx).trans (q.right _ hy).symm)
  have hr := he.route_eq (show i ≤ k-1 by omega) (by rw [q.left _ hx]; omega)
  intro hh
  apply q.disjoint x hx y hy
  rw [Path.code,Path.code,ite_eq_left (q.present hx'),ite_eq_left (q.present hy'),
    (lastSeg_eq (hc _ hx') (by rw [q.left _ hx]; omega)).2.2.2,
    (lastSeg_eq (hc _ hy') (by rw [q.right _ hy]; omega)).2.2.2,hr,hh]

end Alpha
end StanleyM3.Disjoint
