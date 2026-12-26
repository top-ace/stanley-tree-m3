module
public import StanleyM3.Three.Stripped

/-! First and second readings at zero increments. They remember
ordered derivatives, including repeated indices. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_mul pderiv_comm pderiv_X_self pderiv_X_of_ne)

def read (i : ℕ) (F : R) := clearMarks (pderiv i F)
def read2 (i j : ℕ) (F : R) := read i (pderiv j F)

theorem read_mul (i : ℕ) (F G : R) :
    read i (F*G) = read i F * clearMarks G + clearMarks F * read i G := by
  rw [read,read,read,pderiv_mul,map_add,map_mul,map_mul]

theorem read2_mul (i j : ℕ) (F G : R) :
    read2 i j (F*G) = read2 i j F * clearMarks G + read j F * read i G +
      (read i F * read j G + clearMarks F * read2 i j G) := by
  simp only [read2,read,pderiv_mul,map_add,map_mul]

theorem read_add (i : ℕ) (F G : R) : read i (F+G) = read i F + read i G := by
  rw [read,map_add,map_add];rfl

theorem read2_add (i j : ℕ) (F G : R) : read2 i j (F+G) = read2 i j F + read2 i j G := by
  rw [read2,map_add,read_add];rfl

theorem read_sq (i : ℕ) (F : R) :
    read i (F^2) = 2*read i F*clearMarks F := by rw [sq,read_mul];ring

theorem read_p (i j : ℕ) : read i (p j) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · rw [read,h,ite_eq_left rfl,show pderiv j (p j) = 1 from pderiv_X_self j,map_one]
  rw [read,ite_eq_right h,show pderiv i (p j) = 0 from pderiv_X_of_ne (Ne.symm h),map_zero]

theorem read_thin {d : ℕ → ℕ} (ht : Thin d n F) (hi : n < d i) : read i F = 0 := by
  rw [read,thin_limit ht hi,map_zero]

theorem read2_thin {d : ℕ → ℕ} (ht : Thin d n F) (hi : n < d i + d j) :
    read2 i j F = 0 := by
  by_cases he : n < d j
  · rw [read2,read,thin_limit ht he,map_zero,map_zero]
  exact read_thin (thin_after ht j) (by omega)

theorem read_free (hS : ∀ t ∈ S, 1 < t) (hi : i ∈ S) (F : R) (n : ℕ) :
    read i ((free S F).coeff n) = slice n (pderiv i F) := by
  rw [read,free_pd hi (hS _ hi),clear_coeff hS,slice]

theorem read2_free (hS : ∀ t ∈ S, 1 < t) (hi : i ∈ S) (hj : j ∈ S) (F : R) (n : ℕ) :
    read2 i j ((free S F).coeff n) = slice n (pderiv i (pderiv j F)) := by
  rw [read2,free_pd hj (hS _ hj),read_free hS hi]

theorem clear_minor (hS : ∀ t ∈ S, 1 < t) (u : Multiset RTree) : clearMarks (minor S u) = 1 := by
  rw [minor,clear_coeff hS,geom_zero (forest_bound _).2]

theorem clear_root (hS : ∀ t ∈ S, 1 < t) (x : RTree) : clearMarks (root S x) = -1 := by
  rw [root,coeff_neg,map_neg,entries,HighCol.scaled,clear_coeff hS,
    geom_zero (by rw [tail_prefix (x := x) rfl _ x.order_pos,P_zero])]

theorem read_root (hS : ∀ t ∈ S, 1 < t) (hi : i ∈ S) (hx : x.order = a)
    (ha : i < a) : read i (root S x) = -(deriv i x).coeff 0 := by
  rw [root,coeff_neg,entries,HighCol.scaled,read,map_neg,map_neg,
    free_pd hi (hS _ hi),clear_coeff hS,slope_tail hx ha]
  rfl

end StanleyM3.Three

