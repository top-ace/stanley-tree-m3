module
public import StanleyM3.Cross.Noncol
public import StanleyM3.Pairing.Prefix
public import StanleyM3.Pairing.Deck
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}
open Pairing (initial initial_layer Fr emb emb_ne emb_injective)
variable {x y W : Fin m → RTree} {b₀ i₀ t₀ : Fin m} {z : RTree}
variable {F G : R}

/-- Remove the part of weights < n and shift down by n powers of t. -/
def weightTail (F : R) (n : ℕ) : R[X] := wt (F-initial F n) /ₘ X^n

theorem restore_tail (F : R) (n : ℕ) : X^n*weightTail F n=wt (F-initial F n) := by
  have hd : X^n ∣ wt (F-initial F n) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    change layer _ _ = _
    rw [layer_sub,initial_layer,ite_eq_left hi,sub_self]
  obtain ⟨V,hV⟩ := hd
  rw [weightTail,hV,mul_divByMonic_cancel_left _ (monic_X_pow _)]

theorem weightTail_coeff (F : R) (n i : ℕ) : (weightTail F n).coeff i=layer F (i+n) := by
  rw [← coeff_X_pow_mul (weightTail F n),restore_tail]
  change layer _ _ = _
  rw [layer_sub,initial_layer,ite_eq_right (by omega),sub_zero]

theorem tail_sub (h : Agree n F G) :
    wt (F-G)=X^n*(weightTail F n-weightTail G n) := by
  have he : initial F n=initial G n :=
    sum_congr rfl fun _ hi => h _ (mem_range.mp hi)
  rw [mul_sub,restore_tail,restore_tail,← map_sub,he,sub_sub_sub_cancel_right]

def primary (k : ℕ) (t : RTree) := weightTail (tailQ t) k

def secondary (r n : ℕ) (t : RTree) := weightTail (slope r t) n

theorem Mixed.restore_base (g : Mixed a m s c k l h u v) {z z' : RTree}
    (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    wt (centered z.Q z') = X^k*(primary k z-primary k z') := by
  have hk := g.half
  have ha := g.maximal z hz
  have hb := g.maximal z' hz'
  have he : Agree k (tailQ z) (tailQ z') := ((tail_prefix ha).mono (by omega)).trans
    ((show Agree k z.P z'.P from fun i hi => g.failure.prefix i hi z hz z' hz').trans
      ((tail_prefix hb).symm.mono (by omega)))
  rw [primary,primary,← tail_sub he,tailQ,tailQ,ha,hb,sub_sub_sub_cancel_right,centered]


theorem secondary_coeff (r L : ℕ) (x : RTree) (i : ℕ) :
    (secondary r L x).coeff i=layer (slope r x) (i+L) := weightTail_coeff ..

theorem Column.restore (c : Column a k r H l h) {z z' : RTree}
    (hz : z ∈ l+h) (hz' : z' ∈ l+h) :
    wt (grad z r z') = X^H*(secondary r H z-secondary r H z') :=
  tail_sub (c.agree z hz z' hz')

end StanleyM3.Cross
