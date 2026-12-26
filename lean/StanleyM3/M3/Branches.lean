module
public import StanleyM3.Gamma.Main
public import StanleyM3.Cross.Start
public import StanleyM3.Disjoint.Start
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical

/-- A counterexample must split at a present position and the remainder
types are either partly shared or disjoint across the two lists. -/
theorem Comparison.branches (p : Comparison a m s c l h u v) :
    ∃ k, 0 < k ∧ m*k < a ∧ (Cross.Mixed a m s c k l h u v ∨ Disjoint.Alpha a m s c k l h u v) := by
  obtain ⟨k,hk,hf⟩ := Path.first_failure p.toPair
  have ht := Obstruction.onecut p
  have hn := Gamma.gamma p hf
  refine ⟨k,hf.positive,hk,?_⟩
  by_cases h : ∃ x ∈ l, ∃ y ∈ h, Path.code x k = Path.code y k
  · exact .inl ⟨p,hf,ht,hn,h⟩
  push Not at h
  exact .inr ⟨p,hf,ht,h⟩

theorem alternatives_exclusive (p : Cross.Mixed a m s c k l h u v) :
    ¬ Disjoint.Alpha a m s c k l h u v := by
  obtain ⟨x,hx,y,hy,he⟩ := p.shared
  exact fun H => H.disjoint x hx y hy he

end StanleyM3.M3
