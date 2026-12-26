module
public import StanleyM3.HFT.ProfileMinors
public import StanleyM3.Pairing.Deck
public import StanleyM3.Disjoint.Adjacent

/-! Three nonzero paired differences of omitted profiles cannot have
collinear coefficient columns whose entries add to zero. Homogeneous
factors supply the parity obstruction, including the integral content. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open HFT.IntegralTree HFT.Profiles

def integralDiff (x y : RTree) (i : ℕ) := entries false x i - entries false y i

theorem embed_integralDiff (x y : RTree) (i : ℕ) :
    embed (integralDiff x y i) = layer x.P i - layer y.P i := by
  rw [integralDiff,map_sub,embed_entries,embed_entries]
  rfl

variable {x₁ x₂ x₃ y₁ y₂ y₃ : RTree}

theorem odd_triple
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) (hx₃ : x₃ ≠ y₃)
    (ho₁ : x₁.order = y₁.order) (ho₂ : x₂.order = y₂.order) (ho₃ : x₃.order = y₃.order)
    (hn : x₁.order = d) (hs : x₂.order = d) (ht : x₃.order = d)
    (hz : ∀ i < d, integralDiff x₁ y₁ i + integralDiff x₂ y₂ i +
      integralDiff x₃ y₃ i = 0)
    (he : ∀ i < d, ∀ j < d, integralDiff x₁ y₁ i * integralDiff x₂ y₂ j =
      integralDiff x₁ y₁ j * integralDiff x₂ y₂ i) : False := by
  obtain ⟨i,_,hi,hd⟩ := distinguish false hx₁ ho₁
  have h₀ : integralDiff x₁ y₁ i ≠ 0 := sub_ne_zero.mpr hd
  obtain ⟨f,g,c,hfg,hf,hg⟩ := UniqueFactorizationMonoid.exists_reduced_factors _
    h₀ (-integralDiff x₂ y₂ i)
  have hc : c ≠ 0 := left_ne_zero_of_mul (hf.trans_ne h₀)
  have hl (j : ℕ) (hj : j < d) :
      f ∣ integralDiff x₁ y₁ j ∧ g ∣ integralDiff x₂ y₂ j ∧
        f-g ∣ integralDiff x₃ y₃ j := by
    have h : f * (-integralDiff x₂ y₂ j) = g * integralDiff x₁ y₁ j := by
      apply mul_left_cancel₀ hc
      rw [← mul_assoc,← mul_assoc,hf,hg,mul_neg,he i (hi.trans_eq hn) j hj,neg_mul,mul_comm]
    obtain ⟨h₁,h₂,h₃⟩ := labels hfg h
    refine ⟨h₁,dvd_neg.mp h₂,?_⟩
    rw [sub_neg_eq_add,eq_neg_of_add_eq_zero_left (hz j hj)] at h₃
    exact dvd_neg.mp h₃
  exact parity_clash f g
    (odd_label false hx₁ ho₁ (fun j _ hj => (hl _ (hj.trans_eq hn)).1))
    (odd_label false hx₂ ho₂ (fun j _ hj => (hl _ (hj.trans_eq hs)).2.1))
    (odd_label false hx₃ ho₃ (fun j _ hj => (hl _ (hj.trans_eq ht)).2.2))

theorem no_collinear_pairs
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) (hx₃ : x₃ ≠ y₃)
    (ho₁ : x₁.order = d) (ho₂ : x₂.order = d) (ho₃ : x₃.order = d)
    (hp₁ : y₁.order = d) (hp₂ : y₂.order = d) (hp₃ : y₃.order = d)
    (hz : ∀ i < d, (layer x₁.P i - layer y₁.P i) + (layer x₂.P i - layer y₂.P i) +
      (layer x₃.P i - layer y₃.P i) = 0)
    (he : ∀ i < d, ∀ j < d,
      (layer x₁.P i - layer y₁.P i) * (layer x₂.P j - layer y₂.P j) =
      (layer x₁.P j - layer y₁.P j) * (layer x₂.P i - layer y₂.P i)) : False := by
  apply odd_triple hx₁ hx₂ hx₃ (ho₁.trans hp₁.symm) (ho₂.trans hp₂.symm)
    (ho₃.trans hp₃.symm) ho₁ ho₂ ho₃
  · intro i hi
    apply HFT.IntegralTree.injective
    simp only [map_add,embed_integralDiff,map_zero,hz i hi]
  intro i hi j hj
  apply HFT.IntegralTree.injective
  simp only [map_mul,embed_integralDiff,he i hi j hj]

end StanleyM3.Three

