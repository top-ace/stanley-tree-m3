module
public import StanleyM3.HighCol.LabelRows
public import StanleyM3.HighCol.Linear

/-! A first failure with varying upper trees and a type shared by opposite rows. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

def kind (k : ℕ) (x : RTree) := upper x k

def tag (k : ℕ) (x : RTree) := layer x.P k

def contact (k : ℕ) (x y : RTree) := rho (kind k x) (kind k y)

def gamma (k i : ℕ) (x : RTree) := layer (kind k x).P i

/-- The usual costs with two free variables. The dummy index zero is
assigned cost one so the free-cost bookkeeping applies literally. -/
def rate (a k i : ℕ) := if i = a ∨ i = a-k then 0 else max 1 i

def line (a k : ℕ) := scaled (cost (rate a k))

structure Mixed (a m s c k : ℕ) (l h u v : Multiset RTree) : Prop
    extends Comparison a m s c l h u v where
  failure : Failure a (l+h) k
  table : Table (l+h) a
  varying : ¬Common (l+h) (fun x => code x k)
  shared : ∃ x ∈ l, ∃ y ∈ h, code x k = code y k

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.swap : Mixed a m s c k h l v u := by
  obtain ⟨x,hx,y,hy,he⟩ := q.shared
  exact ⟨q.toComparison.swap, by rw [add_comm]; exact q.failure,
    by rw [add_comm]; exact q.table, by rw [add_comm]; exact q.varying, y,hy,x,hx,he.symm⟩

theorem Mixed.positive : 0 < k := q.failure.positive

theorem Mixed.half : 2*k < a := q.failure.half

theorem Mixed.narrow : m*k < a := (q.room q.failure.prefix).1.trans_lt q.gap_lt

theorem Mixed.below (he : u ≠ v) : s < a-k := by
  have hm := q.failure.before.marks
  rw [Nat.sub_add_cancel q.positive] at hm
  exact q.active he q.positive q.failure.prefix hm

theorem Mixed.present (hx : x ∈ l+h) : Present x k := by
  by_contra hn
  have he (y) (hy : y ∈ l+h) : ¬Present y k := by
    rw [show Present y k = Present x k from q.table.present q.maximal q.half y hy x hx]
    exact hn
  apply q.varying
  intro y hy z hz
  simp [Path.code,he y hy,he z hz]

theorem Mixed.one (hx : x ∈ l+h) : number x (a-k) = 1 := by
  have he := indicator x q.positive (q.half.le.trans_eq (q.maximal x hx).symm)
  rwa [q.maximal x hx,ite_eq_left (q.present hx)] at he

theorem Mixed.kind_order (hx : x ∈ l+h) : (kind k x).order = k :=
  (q.present hx).upper_order q.positive

theorem Mixed.kind_shared : ∃ x ∈ l, ∃ y ∈ h, kind k x = kind k y := by
  obtain ⟨x,hx,y,hy,he⟩ := q.shared
  exact ⟨x,hx,y,hy,(code_eq_iff.mp he).2 (q.present (Multiset.mem_add.mpr (.inl hx)))⟩

theorem Mixed.kind_varying : ¬Common (l+h) (kind k) := by
  intro he
  apply q.varying
  intro x hx y hy
  exact code_eq_iff.mpr ⟨iff_of_true (q.present hx) (q.present hy),fun _ => he x hx y hy⟩

theorem Mixed.slope_sub (hx : x ∈ l+h) (hy : y ∈ l+h) :
    slope (a-k) y - slope (a-k) x =
      tag k y - tag k x + ((kind k y).Q - (kind k x).Q) := by
  have hs := q.failure.before.upper.same hy hx ((q.maximal y hy).trans (q.maximal x hx).symm)
  have he := hs.first_eq q.positive (q.half.trans_eq (q.maximal y hy).symm)
    (fun i hi => q.failure.prefix i hi y hy x hx)
  rw [E_eq (q.maximal y hy),E_eq (q.maximal x hx),extra,extra,
      ite_eq_left (q.present hy),ite_eq_left (q.present hx)] at he
  exact he

theorem Mixed.free : Free a k (rate a k) := by
  refine ⟨q.positive,q.half,by simp [rate],by simp [rate],fun i h₁ h₂ => ?_⟩
  simp [rate,h₁,h₂]

theorem Mixed.account : ∃ w, Book a m s k l h u v (rate a k) w 1 0 := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨w,ε,η,b⟩ := q.book q.free (fun y hy z hz => (q.one hy).trans (q.one hz).symm)
  have he : ε = 1 := (b.counts x (by simp [hx])).symm.trans (q.one (by simp [hx]))
  have hn : η = 0 := by
    by_contra h
    exact (q.below (b.extra h).1).not_ge (b.extra h).2
  exact ⟨w,by rwa [he,hn] at b⟩

theorem Mixed.rows (b : Book a m s k l h u v (rate a k) w 1 0) :
    Rows (line a k) l h w ∧ Rows (line a k) h l w :=
  HighCol.book_rows q.toPair b

end StanleyM3.Cross
