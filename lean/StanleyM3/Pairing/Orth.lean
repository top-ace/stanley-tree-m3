module
public import StanleyM3.Pairing.OrthPlane

/-! The orthogonal-column lemma. Its starting weight n can also be
chosen after discarding terms already orthogonal to the inverse. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {f : RTree → R}

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
include w

theorem inverse_plane
    (h₀ : ∀ i, contrast Fr 3 (D.level f i) = 0)
    (ht : form Fr 3 (D.col (label k)) (D.level f n) = 0)
    (hs : form Fr 3 (D.level f n) (D.level f n) = 0)
    (hn : D.level f n ∉ affineLine (D.col (label k)))
    (hp : ∀ i, n ≤ i → i < n+k →
      D.level f i ∈ affinePlane (D.col (label k)) (D.level f n))
    (hlo : ∀ i < n, ∀ j, i+j < n+2*k →
      form Fr 3 (D.level f i) (D.level (invPoly (a+k)) j) = 0)
    (hY : ∀ i < n+2*k, contrast Fr 3 (D.level (fun z => f z * invPoly (a+k) z) i) = 0)
    (hi : i < 2*k) :
    D.level (invPoly (a+k)) i ∈ affinePlane (D.col (label k)) (D.level f n) := by
  have hv := w.plane_ready D (h₀ n) ht hs
  have ha := w.short
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply orth_plane (D.apart w) hv hn (D.contrast_zero w.inverse_sum (by omega))
      (D.label_zero w.inverse_theta (by omega))
    have he := hY (n+i) (by omega)
    rw [D.level_mul,map_sum,sum_eq_single_of_mem (n,i) (by simp)] at he
    · exact he
    rintro ⟨v,j⟩ hj hne
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj hne
    change contrast Fr 3 (D.level f v * D.level (invPoly (a+k)) j) = 0
    by_cases hl : v < n
    · exact hlo v hl j (by omega)
    by_cases hh : v < n+k
    · exact hv.plane le_rfl (hp v (by omega) hh) (ih j (by omega) (by omega))
    obtain ⟨c,hc⟩ := w.inverse_common D (i := j) (by omega)
    rw [hc,mul_smul_comm,mul_one,map_smul,h₀,smul_zero]

theorem orth_after
    (h₀ : ∀ i, contrast Fr 3 (D.level f i) = 0)
    (ht : form Fr 3 (D.col (label k)) (D.level f n) = 0)
    (hs : form Fr 3 (D.level f n) (D.level f n) = 0)
    (hp : D.level f n ∉ affineLine (D.col (label k)) →
      ∀ i, n ≤ i → i < n+k → D.level f i ∈ affinePlane (D.col (label k)) (D.level f n))
    (hlo : ∀ i < n, ∀ j, i+j < n+2*k →
      form Fr 3 (D.level f i) (D.level (invPoly (a+k)) j) = 0)
    (hY : ∀ i < n+2*k, contrast Fr 3 (D.level (fun z => f z * invPoly (a+k) z) i) = 0) :
    D.level f n ∈ affineLine (D.col (label k)) := by
  by_contra hn
  have hv := w.plane_ready D (h₀ n) ht hs
  have hb := fun i (hi : i < 2*k) =>
    w.inverse_back D (base_plane _ _) (fun _ hj =>
      w.inverse_plane D h₀ ht hs hn (hp hn) hlo hY hj) hi
  have he := w.orthsum D
  rw [sum_eq_zero] at he
  · exact mul_ne_zero (neg_ne_zero.mpr (two_ne_zero : (2:Fr) ≠ 0)) (emb_ne w.nonzero) he.symm
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
  exact hv.plane le_rfl (hb _ (by omega)) (hb _ (by omega))

end Unmatched

/-- For a column starting in weight n, the three orthogonality
conditions and k successive plane memberships force an affine lead. -/
theorem orth (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
    (hf : ∀ z ∈ l+h, Agree n (f z) 0)
    (h₀ : ∀ i, contrast Fr 3 (D.level f i) = 0)
    (ht : form Fr 3 (D.col (label k)) (D.level f n) = 0)
    (hs : form Fr 3 (D.level f n) (D.level f n) = 0)
    (hp : ∀ i, n ≤ i → i < n+k → D.level f i ∈ affinePlane (D.col (label k)) (D.level f n))
    (hY : Agree (n+2*k) (bracket l h (fun z => f z * invPoly (a+k) z)) 0) :
    D.level f n ∈ affineLine (D.col (label k)) := by
  apply w.orth_after D h₀ ht hs (fun _ => hp) _ (fun _ hi => D.contrast_zero hY hi)
  intro i hi j _
  rw [D.level_low hf hi,map_zero,LinearMap.zero_apply]

end StanleyM3.Pairing

