module
public import StanleyM3.HFT.WeightedSum
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

def Width (K : Type) [Field K] [Algebra K E] (u : E) (k : ℕ) (P : E[X]) :=
  ∀ i, ∃ f : K[X], f.natDegree ≤ k ∧ aeval u f = P.coeff i

variable {P Q : E[X]} {h : ℕ}

theorem width_map (P : K[X]) (u : E) : Width K u 0 (P.map (algebraMap K E)) := by
  intro i
  exact ⟨C (P.coeff i),by simp,by rw [coeff_map,aeval_C]⟩

theorem Width.sub (a : Width K u k P) (b : Width K u k Q) : Width K u k (P-Q) := by
  intro i
  obtain ⟨f,hf,ef⟩ := a i
  obtain ⟨g,hg,eg⟩ := b i
  exact ⟨f-g,(natDegree_sub_le _ _).trans (max_le hf hg),by rw [coeff_sub,map_sub,ef,eg]⟩

theorem Width.mul (a : Width K u k P) (b : Width K u h Q) : Width K u (k+h) (P*Q) := by
  choose f hf ef using a
  choose g hg eg using b
  intro i
  refine ⟨∑ x ∈ Finset.antidiagonal i, f x.1 * g x.2,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hf _) (hg _))
  rw [coeff_mul,map_sum]
  simp only [map_mul,ef,eg]

open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

def count (j : ℕ) (l : Multiset RTree) :=
  (l.map (fun x => if x.order = j then 1 else 0 : RTree → ℕ)).sum

theorem width_child (π : R →+* E) (hz : Z.order ≤ j) :
    Width (lower π (j-1)) (π (StanleyM3.p j)) (if Z.order = j then 1 else 0) (Z.D.map π) := by
  split
  next ho =>
    rw [remove_top ho,Polynomial.map_add,Polynomial.map_C,← coord_back π (low_A j Z)]
    intro i
    let f := partA π j Z
    refine ⟨C (f.coeff i) + (if i = 0 then X else 0), ?_,?_⟩
    · apply (natDegree_add_le _ _).trans
      split <;> simp
    rw [map_add,aeval_C,coeff_add,coeff_C,coeff_map]
    split <;> simp [f,partA]
  next h =>
    have hl : LowPoly j Z.D := cut_tree (by omega : Z.order ≤ j-1)
    rw [← coord_back π hl]
    exact width_map _ _

theorem width_forest (π : R →+* E) (hl : ∀ Z ∈ l, Z.order ≤ j) :
    Width (lower π (j-1)) (π (StanleyM3.p j)) (count j l) ((l.map D).prod.map π) := by
  induction l using Multiset.induction_on with
  | empty =>
    simp only [count,Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero,Polynomial.map_one]
    simpa only [Polynomial.map_one] using width_map (1 : (lower π (j-1))[X]) (π (StanleyM3.p j))
  | cons x l ih =>
    have hh := (width_child π (hl _ (Multiset.mem_cons_self ..))).mul
      (ih (fun _ hy => hl _ (Multiset.mem_cons_of_mem hy)))
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    simpa only [count,Multiset.map_cons,Multiset.sum_cons] using hh

theorem width_core (π : R →+* E) (hs : Short j X₀) (hk : count j X₀.children = k) :
    Width (lower π (j-1)) (π (StanleyM3.p j)) k (X₀.L.map π) := by
  have he := (width_map (X : (lower π (j-1))[X]) (π (StanleyM3.p j))).mul (width_forest π hs)
  rw [Polynomial.map_X,zero_add,hk] at he
  rw [L_eq,Polynomial.map_mul,Polynomial.map_X]
  exact he
end StanleyM3.HFT.WeightFace
