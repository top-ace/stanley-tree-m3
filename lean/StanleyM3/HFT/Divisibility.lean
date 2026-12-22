module
public import StanleyM3.HFT.Reduction
public import Mathlib.RingTheory.Polynomial.Radical
@[expose] public section
noncomputable section
namespace StanleyM3.HFT
open RTree Polynomial UniqueFactorizationMonoid EuclideanDomain

variable {K : Type} [Field K]

theorem derivative_cover (d b : K[X])
    (cover : ∀ q : K[X], Prime q → q ∣ d → q ∣ b) :
    d ∣ derivative d * b := by
  classical
  have hr : radical d ∣ b := by
    unfold radical
    apply Finset.prod_dvd_of_isRelPrime
    · exact pairwise_primeFactors_isRelPrime
    intro q hq
    have h := mem_primeFactors.mp hq
    exact cover q (prime_of_normalized_factor q h) (dvd_of_mem_normalizedFactors h)
  rw [mul_comm]
  simpa only [radical_mul_divRadical] using mul_dvd_mul hr (divRadical_dvd_derivative d)

theorem prime_in_forest {q : K[X]} (hq : Prime q) (π : R →+* K)
    (s : Multiset RTree) (hd : q ∣ (s.map D).prod.map π) :
    ∃ x ∈ s, q ∣ x.D.map π := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.map_one] at hd
    exact (hq.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,hq.dvd_mul] at hd
    rcases hd with h|h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y,hy,e⟩ := ih h
      exact ⟨y,Multiset.mem_cons_of_mem hy,e⟩

/-- A partner contributes either its full polynomial (smaller order) or
a difference with the initial power of T removed (equal order). -/
def Supplies {A : Type} [CommRing A] (d y b : A[X]) : Prop :=
  y ∣ b ∨ ∃ (v : A[X]) (e : ℕ), y - d = X ^ e * v ∧ v ∣ b

theorem Supplies.covers {d y b q : K[X]} (hs : Supplies d y b)
    (hn : d.coeff 0 ≠ 0) (hq : Prime q) (hd : q ∣ d) (hy : q ∣ y) :
    q ∣ b := by
  rcases hs with h | ⟨v,e,hv,hb⟩
  · exact hy.trans h
  have h := dvd_sub hy hd
  rw [hv, hq.dvd_mul] at h
  rcases h with hx | h
  · have hX := hq.dvd_of_dvd_pow hx
    exact (hn (X_dvd_iff.mp ((hq.irreducible.dvd_symm irreducible_X hX).trans hd))).elim
  · exact h.trans hb

/-- The divisibility step in the proof of small indices. No assumptions
on repeated roots or distinct choices of partners are needed. -/
theorem D_dvd_B (π : R →+* K) {s t : Multiset RTree} {x : RTree}
    (hx : x ∈ s) (hu : π x.U ≠ 0)
    (he : (s.map D).prod.map π = (t.map D).prod.map π)
    (b : K[X]) (cover : ∀ y ∈ t, Supplies (x.D.map π) (y.D.map π) b) :
    x.D.map π ∣ derivative (x.L.map π) * b := by
  have hn : (x.D.map π).coeff 0 ≠ 0 := by
    rw [coeff_map, RTree.D_eq, L_eq]
    simpa using hu
  have deriv : derivative (x.D.map π) = derivative (x.L.map π) := by
    rw [RTree.D_eq, Polynomial.map_add, Polynomial.map_C, derivative_add, derivative_C, add_zero]
  rw [← deriv]
  apply derivative_cover
  intro q hq hd
  have h : x.D.map π ∣ (s.map D).prod.map π := by
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul]
    exact dvd_mul_right _ _
  rw [he] at h
  obtain ⟨y,hy,hdy⟩ := prime_in_forest hq π t (hd.trans h)
  exact (cover y hy).covers hn hq hd hdy

end StanleyM3.HFT
