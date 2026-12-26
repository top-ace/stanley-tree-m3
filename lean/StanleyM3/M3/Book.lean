module
public import StanleyM3.Pairing.Costing

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical

structure Free (a k : ℕ) (d : ℕ → ℕ) : Prop where
  pos : 0 < k
  half : 2*k < a
  x : d a = 0
  z : d (a-k) = 0
  other : ∀ i, i ≠ a → i ≠ a-k → 0 < d i

def kept (u v : Multiset RTree) : Multiset RTree := if u=v then 0 else u
def focus (l h u v : Multiset RTree) := delta l h (kept u v) (kept v u)
def core (l h : Multiset RTree) := forest l - forest h
def minor (u v : Multiset RTree) := forest (kept u v) - forest (kept v u)
def part (d : ℕ → ℕ) (w : ℕ) (F : R) := (cost d F).coeff w
def origin (a k ε : ℕ) : R := 1 + ε * p (a-k)

structure Book (a m s k : ℕ) (l h u v : Multiset RTree) (d : ℕ → ℕ) (w ε η : ℕ) : Prop where
  free : Free a k d
  pos : 0 < w
  eps : ε ≤ 1
  eta : η ≤ 1
  extra : η ≠ 0 → u ≠ v ∧ a-k ≤ s
  counts : ∀ x ∈ l+h, Path.number x (a-k) = ε
  large : ∀ x ∈ l+h, part d 0 (tailQ x) = origin a k ε
  left : part d 0 (forest (kept u v)) = origin a k η
  right : part d 0 (forest (kept v u)) = origin a k η
  small : X^w ∣ cost d (minor u v)
  big : X^w ∣ cost d (core l h)
  full : X^w ∣ cost d (focus l h u v)
  equation : part d w (focus l h u v) = origin a k η * part d w (core l h) +
    part d w (minor u v)*(p a+origin a k ε)^m
  nonzero : subst a (-origin a k ε) (part d w (core l h)) ≠ 0
  lower : Agree ((m-1)*a+s+1) (part d w (focus l h u v)) 0
  upper : (wt (part d w (focus l h u v))).natDegree ≤ m*a+total (kept u v)
  small_degree : (wt (part d w (minor u v))).natDegree ≤ s

end StanleyM3.M3
