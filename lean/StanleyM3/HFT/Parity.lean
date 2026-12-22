module
public import StanleyM3.HFT.ReflectRoot
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem degree_half [CharZero K] (hc : Cyclotomic K) (hr : 0 < r)
    (hz : IsPrimitiveRoot z r) {c e : K} (he : e ≠ 0)
    (hl : algebraMap K E e * z^j = algebraMap K E c) (hj : 0 < j) (hj' : j < r) :
    r = 2*j ∧ e = -c := by
  have hne := (map_ne_zero_iff _ (algebraMap K E).injective).mpr he
  have hp : z^j = algebraMap K E (c/e) := by
    rw [map_div₀,eq_div_iff hne,mul_comm,hl]
  have hd := pure_power hc hr hz hp
  have hm := (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)).symm
  have hh : (z^j)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,← hm,hz.pow_eq_one]
  have hn : z^j ≠ 1 := fun h => hj'.not_ge (Nat.le_of_dvd hj (hz.dvd_of_pow_eq_one _ h))
  have heq := (sq_eq_one_iff.mp hh).resolve_left hn
  rw [heq,mul_neg_one] at hl
  exact ⟨hm,(algebraMap K E).injective (by rw [map_neg,← hl,neg_neg])⟩

variable {T : ℕ → E}
def Parameter (K : Type) [Field K] [Algebra K E] (u : E) (j : ℕ) (t : E) :=
  Transcendental K t ∧ ∃ P : K[X], 0 < P.natDegree ∧ P.natDegree < j ∧ aeval t P = u

theorem parity [CharZero K] [IsAlgClosed E] (hc : Cyclotomic K) (hw : Place.Base K w)
    (h : Shape A B j d) (base : (curve A B u v).IsRoot s) (hi : Index w (curve A B u v) s z T) (hu : w u < w s^j)
    (all : ∀ t, (curve A B u v).IsRoot t → Parameter K u j t) :
    ∃ P Q : K[X], 0 < P.natDegree ∧ P.natDegree < j ∧ j+d = 2*P.natDegree ∧
      Q.natDegree = P.natDegree ∧ Q.leadingCoeff = -P.leadingCoeff ∧
      ∀ i, aeval (T i) P = u ∨ aeval (T i) Q = u := by
  have ht := fun i => (all _ (hi.root i)).1
  choose R h₁ h₂ h₃ using (fun i => (all _ (hi.root i)).2)
  have he (i : ℕ) : R (i+2) = R i := by
    apply transcendental_iff_injective.mp (ht i)
    rw [h₃ i]
    apply step_two hc hw h hi hu i _ (h₃ (i+2))
    rw [← h₃ (i+1)]
    exact poly_mem _ _
  have hsame : ∀ i, R i = R 0 ∨ R i = R 1 := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => exact .inl rfl
    | one => exact .inr rfl
    | more i ih _ => rwa [he]
  have h₀ : T 0 = s := by
    exact (hi.unique hw base hi.degree (by rw [pow_zero,one_mul,sub_self,map_zero]; exact zero_lt_one.trans hi.large)).symm
  have e := hi.near 1
  rw [pow_one] at e
  obtain ⟨hdeg,hc'⟩ := leading_match hw hi.large hi.prim.pow_eq_one hi.degree e
    (h₁ 0) (h₁ 1) (by rw [h₃ 1,← h₀,h₃ 0])
  have hd := (h.monic u v).2
  have hlt := h₂ 0
  have hp := h.hd
  obtain ⟨hr,hs⟩ := degree_half hc hi.degree hi.prim
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (h₁ 1))) hc' (h₁ 0) (by omega)
  refine ⟨R 0,R 1,h₁ 0,h₂ 0,hd.symm.trans hr,hdeg,hs,?_⟩
  intro i
  rcases hsame i with hx|hx
  · exact Or.inl (hx ▸ h₃ i)
  exact Or.inr (hx ▸ h₃ i)
end StanleyM3.HFT.Branch
