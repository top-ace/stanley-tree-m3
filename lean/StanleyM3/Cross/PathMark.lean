module
public import StanleyM3.Cross.Axes

/-! Transfer from a branch to the descendant just below the paired cut.
Differentiating the truncated product gives the next column with all
costs up to d+j, even when j is not an actual position. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

theorem off_degree (P : List RTree) : (wt (off P)).natDegree ≤ span P := by
  induction P with
  | nil => simp [off,span]
  | cons w P ih =>
    rw [off,map_mul,span]
    exact natDegree_mul_le.trans (Nat.add_le_add w.P_degree.le ih)

theorem trunk_degree (h : Present z k) : (wt (product z k)).natDegree ≤ k :=
  (off_degree _).trans_eq h.spec.1

theorem sub_order (h : Present z k) (hz : z.order = a) : (lower z k).order = a-k := by
  have := h.add_order;omega

theorem present_shift (h : Present z k) (hb : k+(k+j) ≤ z.order) :
    Present (lower z k) j ↔ Present z (k+j) := by
  constructor
  · rintro ⟨q,y,hs,he⟩
    exact hs ▸ prefix_present h he.symm
  intro hj
  obtain ⟨q,_,he,hs⟩ := nested_positions h hj (by omega) hb
  exact ⟨q,_,by omega,he.symm⟩

theorem Frames.trunk (f : Frames a k d x y W P) (hk : 2*k ≤ a)
    {v : Fin m → RTree} (ho : ∀ i,(v i).order=a)
    (hv : ∀ i,v i = plug P (link (W i) (lower (v i) k))) (i : Fin m) :
    product (v i) k = off P*(W i).P := by
  have he : plug (P++[W i]) (lower (v i) k) = v i := by
    rw [plug_append]
    exact (hv i).symm
  have hh : span (P++[W i]) = k := by
    rw [span_append,span,span,add_zero,f.size,f.length]
  rw [product,(identify (by rw [ho];exact hk) hh he).1,off_append,off,off,mul_one]

variable (g : Opening a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g

theorem Opening.low_order (hz : z ∈ l+h) : (lower z k).order = a-k :=
  sub_order (g.present hz) (g.maximal z hz)

theorem Opening.lower_present (hh : 2*(k+j) < a) (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Present (lower z k) j ↔ Present (lower z' k) j := by
  rw [present_shift (g.present hz) (by rw [g.maximal z hz];omega),
    present_shift (g.present hz') (by rw [g.maximal z' hz'];omega)]
  exact Iff.of_eq (g.table.present g.maximal hh z hz z' hz')

include f

theorem Frames.path_prefix (hz : z ∈ l+h) :
    Agree (a-k+d) z.Q (product z k*(lower z k).Q) := by
  rcases Multiset.mem_add.mp hz with hx|hy
  · obtain ⟨i,rfl⟩ := g.paired.cover_left hx
    rw [f.trunk g.half.le g.left_order f.left]
    exact f.prefixQ f.left f.left_size _
  obtain ⟨i,rfl⟩ := g.paired.cover_right hy
  rw [f.trunk g.half.le g.right_order f.right]
  exact f.prefixQ f.right f.right_size _

theorem Frames.transfer (hz : z ∈ l+h) (hh : k < a-k-j) :
    Agree (d+j) (slope (a-k-j) z) (product z k*E (lower z k) j) := by
  have hv := (f.path_prefix g hz).pd (a-k-j)
  rw [pderiv_mul,Connected.pderiv_of_degree ((trunk_degree (g.present hz)).trans_lt hh),
    zero_mul,zero_add,← E_eq (g.low_order hz) j,show a-k+d-(a-k-j)=d+j by omega] at hv
  exact hv

theorem Frames.first (hz : z ∈ l+h) :
    Agree d (slope (a-k) z) (product z k) := by
  have hh := f.transfer g (j:=0) hz (by have := g.half;omega)
  rwa [Nat.add_zero,Nat.sub_zero,E_zero,mul_one] at hh

theorem Frames.trunks (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    Agree H (product z k) (product z' k) :=
  ((f.first g hz).symm.mono (f.height g).le).trans
    ((g.initial_column.agree z hz z' hz').trans ((f.first g hz').mono (f.height g).le))

end StanleyM3.Cross
