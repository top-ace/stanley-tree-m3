module
public import StanleyM3.Moments.PolygonRoots
public import StanleyM3.HFT.Totient
public import StanleyM3.HFT.PureExtension
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! A primitive m-th root lies in the extension obtained by adjoining
a square root of the top coefficient. Irreducibility of the cyclotomic
polynomial then leaves only m = 3, 4 or 6. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Moments
open Polynomial
variable {K E : Type*} [Field K] [Field E] {m : ℕ}
variable {b : Fin m → K} {q : K[X]} {t ζ : E}

theorem slope_map (φ : K →+* E) (b : Fin m → K) (i j : Fin m) :
    φ (slope b i j) = slope (φ ∘ b) i j := by
  rw [slope,map_div₀,map_add,map_sub,alpha_map,alpha_map]
  rfl

variable [CharZero K] [CharZero E]

omit [CharZero K] in
theorem Quadratic.primitive_expression (h : Quadratic b q) (φ : K →+* E)
    (ht : t^2 = φ (q.coeff 2)) (hζ : IsPrimitiveRoot ζ m) :
    ∃ s : K, s^2 ≠ q.coeff 2 ∧ φ s - t ≠ 0 ∧ ζ = (φ s + t) / (φ s - t) := by
  have hm := h.size
  let i : Fin m := ⟨0,by omega⟩
  have ht' : t^2 = (q.map φ).coeff 2 := by rw [coeff_map,ht]
  obtain ⟨j,hj⟩ := (h.map φ).turn_onto ht' i hζ.pow_eq_one
  have hij : i ≠ j := fun he => hζ.ne_one (by omega)
    (hj.symm.trans (((h.map φ).turn_eq_one ht').mpr he))
  have hs : slope b i j ^ 2 ≠ q.coeff 2 := by
    intro he
    apply (h.map φ).slope_sq_ne hij
    rw [coeff_map,← slope_map,← map_pow,he]
  refine ⟨slope b i j,hs,?_,?_⟩
  · rw [slope_map]
    exact (h.map φ).den_ne ht' hij
  rw [slope_map,← hj,turn,ite_eq_right hij]

omit [CharZero K] in
theorem Quadratic.primitive_degree [Algebra K E] (h : Quadratic b q)
    (ht : t^2 = algebraMap K E (q.coeff 2)) (hζ : IsPrimitiveRoot ζ m) :
    (minpoly K ζ).natDegree ≤ 2 := by
  obtain ⟨s,hs,hd,he⟩ := h.primitive_expression (algebraMap K E) ht hζ
  let a := s^2 - q.coeff 2
  let c := -2 * (s^2 + q.coeff 2)
  let P : K[X] := C a * X^2 + C c * X + C a
  have hp : P.natDegree = 2 := natDegree_quadratic (sub_ne_zero.mpr hs)
  have hz : aeval ζ P = 0 := by
    simp only [P,a,c,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,aeval_C,aeval_X,← ht]
    generalize hx : algebraMap K E s = x at *
    have hh : (x-t) * ζ = x+t := by rw [he,mul_div_cancel₀ _ hd]
    linear_combination ((x+t)*ζ - (x-t)) * hh
  have hne : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by rw [hp]; omega)
  exact (natDegree_le_of_dvd (minpoly.dvd K ζ hz) hne).trans hp.le

theorem small_totient (hm : 3 ≤ m) (hp : m.totient ≤ 2) :
    m = 3 ∨ m = 4 ∨ m = 6 := by
  have h8 : m ≤ 8 := (HFT.half_phi m).trans (by
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp 2))
  have h5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)
  have h7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num)
  have hne5 : m ≠ 5 := by rintro rfl; omega
  have hne7 : m ≠ 7 := by rintro rfl; omega
  have hne8 : m ≠ 8 := by rintro rfl; rw [HFT.phi8] at hp; omega
  omega

theorem Quadratic.classify (h : Quadratic b q) (hc : Irreducible (cyclotomic m K)) :
    m = 3 ∨ m = 4 ∨ m = 6 := by
  have hm := h.size
  let : NeZero m := ⟨by omega⟩
  let F := AlgebraicClosure K
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K F (q.coeff 2)) zero_lt_two
  have hp := h.primitive_degree ht hζ
  rw [← hζ.minpoly_eq_cyclotomic_of_irreducible hc,natDegree_cyclotomic] at hp
  exact small_totient hm hp

/-- Lemma polygon over the rationals, including the degree assertion. -/
theorem polygon_rat {b : Fin m → ℚ} {q : ℚ[X]} (h : Quadratic b q) :
    q.natDegree = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 6) :=
  ⟨h.exact_degree,h.classify (cyclotomic.irreducible_rat (by have := h.size; omega))⟩

/-- The same conclusion over a purely transcendental extension, with
no restriction on the number of variables. -/
theorem polygon_pure (σ : Type) {F : Type} [Field F] [CharZero F]
    [Algebra (MvPolynomial σ ℚ) F] [IsFractionRing (MvPolynomial σ ℚ) F]
    {b : Fin m → F} {q : F[X]} (h : Quadratic b q) :
    q.natDegree = 2 ∧ (m = 3 ∨ m = 4 ∨ m = 6) :=
  ⟨h.exact_degree,h.classify (HFT.cyclotomic_pure σ F (by have := h.size; omega))⟩

end StanleyM3.Moments
