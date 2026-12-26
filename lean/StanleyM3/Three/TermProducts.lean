module
public import StanleyM3.Three.TwoOther

/-! The coefficient of the three-factor product, including the
count of minimal contacts. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}


theorem read_neg (i : ℕ) (A : R) : read i (-A) = -read i A := by rw [read,map_neg,map_neg];rfl
theorem read2_neg (i j : ℕ) (A : R) : read2 i j (-A) = -read2 i j A := by
  rw [read2,map_neg,read_neg];rfl

structure OffProduct (a r z σ : ℕ) (G : R) : Prop where
  ne : clearMarks G ≠ 0
  old : ∀ i, z ≤ i → i ≤ a → read i G = 0
  edge : ∀ i, r ≤ i → i ≤ a → a = r+i+σ →
    read i G = 2*clearMarks G ∨ read i G = 3*clearMarks G

theorem off_product (hb : z+r > a) (hr : r < z)
    (hA : OffTerm a r σ A) (hB : OffTerm a r σ B) (hF : OffTerm a r t F)
    (ht : σ ≤ t) : OffProduct a r z σ (-(A*(B*F))) := by
  constructor
  · rw [map_neg,map_mul,map_mul]
    exact neg_ne_zero.mpr (mul_ne_zero hA.ne (mul_ne_zero hB.ne hF.ne))
  · intro i hi hi'
    rw [read_neg,read_mul,read_mul,hA.past i (by omega) hi' (by omega),
      hB.past i (by omega) hi' (by omega),hF.past i (by omega) hi' (by omega)]
    ring
  intro i hi hi' he
  rw [read_neg,read_mul,read_mul,hA.edge i hi hi' he,hB.edge i hi hi' he,
    map_neg,map_mul,map_mul,map_mul]
  rcases ht.eq_or_lt with rfl|ht
  · right;rw [hF.edge i hi hi' he];ring
  left;rw [hF.past i hi hi' (by omega)];ring

structure OnProduct (a r z σ : ℕ) (G : R) : Prop where
  constant : clearMarks G = 0
  ne : read z G ≠ 0
  old : ∀ i, z < i → i ≤ a → read i G = 0
  choices : ∀ i, r < i → i ≤ a → read i G = 0 ∨ read i G = read z G
  pair : ∀ i, r < i → i ≤ a → a < i+r+σ → read2 z i G = 0

theorem on_product (hb : z+r > a) (hr : r < z) (hz : z < a)
    (hA : OffTerm a r σ A) (hB : OffTerm a r σ B) (hF : OnTerm a r z F) :
    OnProduct a r z σ (-(A*(B*F))) := by
  have h (i : ℕ) : read i (-(A*(B*F))) = -(clearMarks A*(clearMarks B*read i F)) := by
    rw [read_neg,read_mul,read_mul,map_mul,hF.constant]
    ring
  constructor
  · rw [map_neg,map_mul,map_mul,hF.constant];ring
  · rw [h];exact neg_ne_zero.mpr (mul_ne_zero hA.ne (mul_ne_zero hB.ne hF.ne))
  · intro i hi hi';rw [h,hF.past i hi hi'];ring
  · intro i hi hi'
    rw [h,h]
    rcases hF.choices _ hi hi' with he|he
    · left;rw [he];ring
    right;rw [he]
  intro i hi hi' hv
  rw [read2_neg,read2_mul,read2_mul,map_mul,hF.constant,hA.past i hi.le hi' (by omega),
    hB.past i hi.le hi' (by omega),hA.past z hr.le hz.le (by omega),
    hB.past z hr.le hz.le (by omega),hF.pair i hi.le hi']
  ring

theorem array_three {y₁ y₂ y₃ : RTree} (ht : h = y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0)
    (h₁ : HighCol.At (entries S y₁-entries S x) σ A)
    (h₂ : HighCol.At (entries S y₂-entries S x) σ B)
    (h₃ : HighCol.At (entries S y₃-entries S x) t F) :
    HighCol.At (array S h x) (t+2*σ) (A*(B*F)) := by
  rw [ht,array,HighCol.cross_cons,HighCol.cross_cons,HighCol.cross_cons,
    show HighCol.cross (entries S) 0 x = 1 by simp [HighCol.cross],mul_one,
    show t+2*σ = σ+(σ+t) by omega]
  exact h₁.mul (h₂.mul h₃)

end StanleyM3.Three

