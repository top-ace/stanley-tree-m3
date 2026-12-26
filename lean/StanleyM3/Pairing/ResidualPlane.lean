module
public import StanleyM3.Pairing.LabelInverse

/-! The first non-affine coefficient of a short column would generate
its own orthogonal plane. Successive square coefficients then put
the entire remaining column in that plane. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ} {f : RTree → R}

namespace Unmatched
variable (w : Unmatched a 3 s k l h u) (D : Deck 3 l h)
variable (hc : ∀ i, contrast Fr 3 (D.level f i) = 0)
variable (ht : ∀ i, form Fr 3 (D.col (label k)) (D.level f i) = 0)
variable (hs : ∀ i < 2*j, contrast Fr 3 (D.level (fun z => f z ^ 2) i) = 0)
variable (hlo : ∀ i < n, D.level f i ∈ affineLine (D.col (label k)))

include hc ht hs hlo in
theorem residual_self (hn : n < j) :
    form Fr 3 (D.level f n) (D.level f n) = 0 := by
  have he := hs (n+n) (by omega)
  rw [show (fun z => f z ^ 2) = (fun z => f z*f z) from funext fun _ => sq _,
    D.level_mul,map_sum,sum_eq_single_of_mem (n,n) (by simp)] at he
  · exact he
  rintro ⟨i,r⟩ hi hne
  simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at hi hne
  change form Fr 3 (D.level f i) (D.level f r) = 0
  by_cases h : i < n
  · exact orth_line (hc r) (ht r) (hlo i h)
  rw [form_symm]
  exact orth_line (hc i) (ht i) (hlo r (by omega))

include w hc ht hs hlo in
theorem residual_plane (hn : n < j) (hi : n ≤ i) (hj : i ≤ j)
    (he : D.level f n ∉ affineLine (D.col (label k))) :
    D.level f i ∈ affinePlane (D.col (label k)) (D.level f n) := by
  have hv := w.plane_ready D (hc n) (ht n) (residual_self D hc ht hs hlo hn)
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases hi.eq_or_lt with e|hl
    · rw [← e];exact second_plane _ _
    apply orth_plane (D.apart w) hv he (hc i) (ht i)
    have hh := hs (n+i) (by omega)
    rw [show (fun z => f z ^ 2) = (fun z => f z*f z) from funext fun _ => sq _,
      D.level_mul,map_sum,← add_sum_erase _ _ (show (n,i) ∈ antidiagonal (n+i) by simp),
      sum_eq_single_of_mem (i,n) (by simp [Nat.add_comm,hl.ne'])] at hh
    · change form Fr 3 (D.level f n) (D.level f i) +
        form Fr 3 (D.level f i) (D.level f n) = 0 at hh
      rw [form_symm (D.level f i),← two_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
    rintro ⟨r,d⟩ hd hne
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at hd hne
    change form Fr 3 (D.level f r) (D.level f d) = 0
    by_cases hr : r < n
    · exact orth_line (hc d) (ht d) (hlo r hr)
    by_cases hd' : d < n
    · rw [form_symm]
      exact orth_line (hc r) (ht r) (hlo d hd')
    exact hv.plane le_rfl (ih r (by omega) (by omega) (by omega))
      (ih d (by omega) (by omega) (by omega))

end Unmatched
end StanleyM3.Pairing

