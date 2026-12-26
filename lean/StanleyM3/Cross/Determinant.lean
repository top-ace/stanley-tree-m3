module
public import StanleyM3.Cross.Related

@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}

variable {x y : Fin m → RTree}

/-- Exact three-row determinants in the original polynomial ring
before the first change following the initial paired record. -/
theorem Opening.det (g : Opening a m s c k w H l h u v x y)
    (hp : 0 < n) (hn : n < H) (hh : Known l h k n)
    (hq : ∀ i,k+n < orders x y i) (r t i : Fin m) :
    triangle (top a k x) (col (a-(k+n)) x) r t i = 0 := by
  obtain ⟨d,W,P,hW⟩ := g.frames
  have hr : Reach a m s c k w H k d H n l h u v x y W (fun _ => P) :=
    ⟨hW.record g,hp,hn.le,fun i => (hq i).le⟩
  have hc := hr.control hh
  rw [Nat.sub_self] at hc
  have hm : PairedMark a k (a-k-n) x y :=
    ⟨hc,fun i => hr.matched_eq i (hh _ (g.left_mem i) _ (g.right_mem i)) (hq i)⟩
  rw [← Nat.sub_sub]
  exact hm.exact_minor g (by omega) r t i

end StanleyM3.Cross
