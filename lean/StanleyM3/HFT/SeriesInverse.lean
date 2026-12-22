module
public import StanleyM3.HFT.PureDivisors
public import Mathlib.RingTheory.PowerSeries.Inverse
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

def invSeq (f : ℕ → A) (i : ℕ) := coeff i ((mk f).invOfUnit 1)

theorem inv_rec (f : ℕ → A) (n : ℕ) : invSeq f n =
    if n = 0 then 1 else
      -∑ p ∈ Finset.antidiagonal n, if p.2 < n then f p.1*invSeq f p.2 else 0 := by
  unfold invSeq
  rw [coeff_invOfUnit]
  simp only [inv_one,Units.val_one,coeff_mk,neg_mul,one_mul]

theorem twice (f : ℕ → A) (h : f 0 = 1) : invSeq (invSeq f) = f := by
  have h₁ : (mk (invSeq f)) = (mk f).invOfUnit 1 := by ext i; rw [coeff_mk]; rfl
  have h₂ : mk f * mk (invSeq f) = 1 := by
    rw [h₁]; exact mul_invOfUnit _ _ (by rw [constantCoeff_mk,h]; rfl)
  have h₃ : mk (invSeq f) * (mk (invSeq f)).invOfUnit 1 = 1 :=
    mul_invOfUnit _ _ (by rw [constantCoeff_mk,inv_rec,ite_eq_left rfl]; rfl)
  have he : (mk (invSeq f)).invOfUnit 1 = mk f := by
    calc
      _ = mk f * mk (invSeq f) * (mk (invSeq f)).invOfUnit 1 := by rw [h₂,one_mul]
      _ = _ := by rw [mul_assoc,h₃,mul_one]
  funext i
  rw [invSeq,he,coeff_mk]

theorem inv_natural (π : A →+* B) (f : ℕ → A) (n : ℕ) :
    π (invSeq f n) = invSeq (π ∘ f) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [inv_rec,inv_rec (π ∘ f)]
    split
    · exact map_one _
    rw [map_neg,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · next h => rw [map_mul,ih _ h]; rfl
    exact map_zero _

theorem inv_congr {f g : ℕ → A} (h : ∀ i < n, f i = g i) :
    ∀ i < n, invSeq f i = invSeq g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rw [inv_rec,inv_rec g]
    split
    · rfl
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hh := Finset.mem_antidiagonal.mp hb
    split
    · next h' => rw [h _ (by omega),ih b.2 h' (by omega)]
    rfl

theorem inv_cancel (π : A →+* B) {f g : ℕ → A} (hf : f 0 = 1) (hg : g 0 = 1)
    (he : ∀ i < n, π (invSeq f i) = π (invSeq g i)) :
    ∀ i < n, π (f i) = π (g i) := by
  have h : ∀ i < n, invSeq (π ∘ f) i = invSeq (π ∘ g) i :=
    fun i hi => by rw [← inv_natural,← inv_natural]; exact he i hi
  have h' := inv_congr h
  rw [twice _ (by simp [hf]),twice _ (by simp [hg])] at h'
  exact h'

theorem inv_pure (f : ℕ → R) (hf : ∀ i, Pure i (f i)) (n : ℕ) : Pure n (invSeq f n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [inv_rec]
    split
    · next e => simp [Pure,e]
    unfold Pure
    rw [← Finset.sum_neg_distrib,map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← neg_one_mul]
    split
    · next h =>
      rw [map_mul,map_mul,map_mul,map_mul,hf,ih _ h,mul_mul_mul_comm,← pow_add,Finset.mem_antidiagonal.mp hb,map_neg,map_neg,map_one,map_one]; ring
    simp

end StanleyM3.HFT.Profiles
