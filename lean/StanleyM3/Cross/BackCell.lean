module
public import StanleyM3.Cross.Quotient3

/-! Only the two opposite contributions at indices V and V+κ survive before the cut. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (p₁ : Reversal a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ σ κ l h u v x y W₀ P₀ U T F)

include p₁

theorem Reversal.level_lt : V₁+R₁<k := p₁.length_gt.trans_le p₁.old.width

theorem Reversal.step_lt : V₁<A₀ :=
  p₁.young.order.trans_lt (p₁.young.high.trans_le (by have := p₁.total;omega))

theorem Reversal.early_quotient (hb : b<A₀) (hp : Present (cutAt x K 0) b) :
    X^(σ+(V₁+R₁)+1) ∣ dot3 F (cutP (cutAt (cutAt x K) b)) := by
  have hk := p₁.level_lt
  have hv := p₁.young.order
  have hr := p₁.young.high
  have hh := p₁.dist
  have hl := p₁.step_lt
  have ht := p₁.total
  rw [add_assoc]
  have hf := p₁.before_flat hb hp
  apply late_quotient (Y:=cutC K x) p₁.old.trunks (p₁.before_lower hb hp) (cutC_zero ..)
    (by omega) p₁.vector.low (mono_dvd p₁.mass (by omega)) (by
      rw [← add_assoc];exact p₁.prev_high)
  exact (hf.mono (by omega : V₁+R₁+1 ≤ k)).dot (mono_dvd p₁.mass (by omega)) p₁.vector.low

theorem Reversal.before_cells (hb : b<A₀) (hp : Present (cutAt x K 0) b) (j : ℕ) :
    Close (σ+(V₁+R₁)+1) (dot3 F (cell (cutP (cutAt (cutAt x K) b)) j))
      ((if j=V then -dot3 F (cutC (K+A₀) x) else 0) +
       (if j=V₁+R₁ then dot3 F (cutC (K+A₀) x) else 0)) := by
  let Y := cutP (cutAt (cutAt x K) b)
  have hq := p₁.early_quotient hb hp
  have he := p₁.next_index
  have hi := p₁.shifted
  have hk := p₁.level_lt
  have hv := p₁.before_lower hb hp
  have h₀ := p₁.inverse_cell p₁.mass hb hp
  have h₁ := p₁.signal p₁.vector p₁.mass p₁.critical p₁.test_new
  have h₂ := zero_neg_congr h₀ h₁.symm
  by_cases ht : j=V
  · rw [ite_eq_left ht,ite_eq_right (by omega),add_zero,ht]
    exact h₂
  rw [ite_eq_right ht,zero_add]
  by_cases h' : j=V₁+R₁
  · rw [ite_eq_left h',h']
    exact neg_transfer (p₁.kern.last_cell hv he hk hq p₁.vector.low) h₂
  rw [ite_eq_right h',Close,sub_zero]
  rcases lt_or_gt_of_ne h' with hh|hh
  · rcases lt_or_gt_of_ne ht with hm|hm
    · exact flat_cell (mono_dvd p₁.mass (by omega)) hv hm
    exact p₁.kern.no_cell hv he hk hq hm hh
  exact high_cell p₁.vector.low hh

theorem Reversal.before_shift (hb : b<A₀) (hp : Present (cutAt x K 0) b) (n : ℕ) :
    Close (σ+(V₁+R₁)+1) (dot3 F (slice x K (A₀+n) b))
      ((if b=n then -dot3 F (cutC (K+A₀) x) else 0) +
       (if b+κ=n then dot3 F (cutC (K+A₀) x) else 0)) := by
  obtain ⟨B,hB,he⟩ := p₁.before_value (n:=n) p₁.vector hb hp
  have hh := p₁.before_cells hb hp (A₀+n-b)
  have hv := p₁.dist
  have ht := p₁.next_index
  simp only [show A₀+n-b=V ↔ b=n by omega,show A₀+n-b=V₁+R₁ ↔ b+κ=n by omega] at hh
  apply (he.trans (hh.mul_left B)).trans
  apply left_unit _ hB
  exact dvd_add (by split;exact p₁.critical.neg.1;exact dvd_zero _)
    (by split;exact p₁.critical.1;exact dvd_zero _)

end StanleyM3.Cross
