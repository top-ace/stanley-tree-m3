module
public import StanleyM3.Conic.Contacts
public import Mathlib.RingTheory.PowerSeries.Order

/-! Transport all of the finite grid data through a single good
specialization.  In particular the final high-order comparison is
preserved in both directions for every candidate pair. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Conic
open Finset Polynomial Many
open scoped Classical
variable {m n k p q r f N Δ : ℕ} {i j : Fin m}

open Filter
variable {x d : Fin m → O} {W Q V : O[X]}


def readRows (N : ℕ) (x : Fin m → O) (t : ℚ) (i : Fin m) := jet N (x i) t

def contact (x : Fin m → O) (i j : Fin m) := (x i-x j).order.toNat

theorem symmetric (x : Fin m → O) (i j : Fin m) : contact x i j=contact x j i := by
  rw [contact,contact,← neg_sub,PowerSeries.order_neg]

theorem exact_contact (hx : Function.Injective x) (h : i≠j) :
    PowerSeries.X^(contact x i j) ∣ x i-x j ∧
      PowerSeries.coeff (contact x i j) (x i-x j)≠0 :=
  ⟨PowerSeries.X_pow_dvd_iff.mpr fun _ hr =>
    PowerSeries.coeff_of_lt_order_toNat _ hr, PowerSeries.coeff_order (sub_ne_zero.mpr (hx.ne h))⟩

theorem read_mixed (x d : Fin m → O) (N p q : ℕ) :
    Represents N (mixed x d p q) (fun t => mixed (readRows N x t) (readRows N d t) p q) := by
  unfold mixed
  exact Represents.sum (y:=fun i t =>
    ((jet N (d i) t)^p-(-(jet N (d i) t))^p)*(jet N (x i) t)^q)
    (fun i _ => (((represents_jet N (d i)).pow p).sub
      ((represents_jet N (d i)).neg.pow p)).mul ((represents_jet N (x i)).pow q))

theorem read_moment (x d : Fin m → O) (N p : ℕ) :
    Represents N (∑ i,d i*x i^p) (fun t => moments (readRows N x t) (readRows N d t) p) := by
  unfold moments
  exact Represents.sum (y:=fun i t => jet N (d i) t*(jet N (x i) t)^p)
    (fun i _ => (represents_jet N (d i)).mul ((represents_jet N (x i)).pow p))

theorem read_bounds
    (h : ∀ p q,PowerSeries.X^(if p+q<m then Δ+n else Δ) ∣ mixed x d p q)
    (hN : Δ+n≤N) :
    ∀ᶠ t in cofinite, Bounds (readRows N x t) (readRows N d t) Δ n := by
  have hh : ∀ᶠ t in cofinite, ∀ p∈range (m+1),∀ q∈range (m+1),
      Van (if p+q<m then Δ+n else Δ) (mixed (readRows N x t) (readRows N d t) p q) := by
    apply (eventually_all_finset _).mpr
    intro p _
    apply (eventually_all_finset _).mpr
    intro q _
    have he : (if p+q<m then Δ+n else Δ)≤N := by split <;> omega
    filter_upwards [(read_mixed x d N p q).order he] with t ht
    exact ht.mpr (h p q)
  filter_upwards [hh] with t ht p q hp
  exact ht p (mem_range.mpr (by omega)) q (mem_range.mpr (by omega))

theorem read_contacts (hx : Function.Injective x) (d : Fin m → O)
    (hN : ∀ i j,contact x i j+n<N) :
    ∀ᶠ t in cofinite, ∀ i j,i≠j →
      Van (contact x i j) (readRows N x t i-readRows N x t j) ∧
      (readRows N x t i-readRows N x t j).coeff (contact x i j)≠0 ∧
      (Van (contact x i j+n) (readRows N d t i+readRows N d t j) ↔
        PowerSeries.X^(contact x i j+n) ∣ d i+d j) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have hh := (represents_jet N (x i)).sub (represents_jet N (x j))
  have hp := (represents_jet N (d i)).add (represents_jet N (d j))
  have he : contact x i j<N := (Nat.le_add_right ..).trans_lt (hN i j)
  filter_upwards [hh.order he.le,hh.coeff he,hp.order (hN i j).le] with t h₁ h₂ h₃ h
  have hz := exact_contact hx h
  exact ⟨h₁.mpr hz.1,mt h₂.mp hz.2,h₃⟩

theorem read_different (hv : ∃ i j, PowerSeries.coeff 0 (x i) ≠ PowerSeries.coeff 0 (x j))
    (hN : 0<N) :
    ∀ᶠ t in cofinite, ∃ i j, value (readRows N x t) i ≠ value (readRows N x t) j := by
  obtain ⟨i,j,hij⟩ := hv
  have hh := (represents_jet N (x i)).sub (represents_jet N (x j))
  filter_upwards [hh.coeff hN] with t ht
  rw [coeff_sub,map_sub,sub_eq_zero,sub_eq_zero] at ht
  exact ⟨i,j,mt ht.mp hij⟩

end StanleyM3.Conic
