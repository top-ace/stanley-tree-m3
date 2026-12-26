module
public import StanleyM3.HighCol.Affine
public import StanleyM3.HighCol.Match

/-! The normalized inter-class forms at the least varying index. Their
p_(a-k) derivative is p_k, and another coordinate has nonzero constant
derivative. This proves primality, uniqueness and within-class regularity. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul pderiv_C)
open Pairing (cost_partial)
variable {a k i j r ε : ℕ} {x y : RTree} {s : Multiset RTree} {P Q : R}

def label (k : ℕ) (x : RTree) : ℕ := number x k

structure Least (a k : ℕ) (s : Multiset RTree) : Prop where
  pos : 0 < k
  half : 2*k < a
  order : ∀ x ∈ s, x.order = a
  before : ∀ i < k, M3.Common s (fun x => number x i)
  complement : M3.Common s (fun x => number x (a-k))
  varies : ¬M3.Common s (label k)

theorem Least.base (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s) :
    (freeEntry a k x).coeff 0 = (freeEntry a k y).coeff 0 := by
  rw [free_zero q.pos q.half (q.order x hx), free_zero q.pos q.half (q.order y hy),
    show number x (a-k) = number y (a-k) from q.complement x hx y hy]

theorem Least.mixed_zero (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s)
    (he : label k y = label k x) (n : ℕ) :
    pderiv k (pderiv (a-k) ((freeEntry a k y-freeEntry a k x).coeff n)) = 0 := by
  have h₁ : number y k = number x k := he
  have h₂ : number y (a-k) = number x (a-k) := q.complement y hy x hx
  have hd := label_free q.pos q.half
  rw [freeEntry, scaled, scaled, ← map_sub, cost_partial, hd.z, ite_eq_left (by omega),
    Nat.sub_zero, cost_partial, map_sub, map_sub, mixed_on_tail q.pos q.half (q.order y hy),
    mixed_on_tail q.pos q.half (q.order x hx), h₁, h₂, sub_self, map_zero, coeff_zero]
  simp

theorem Least.normal_z (q : Least a k s) (hp : FormOf (freeEntry a k) s (label k) P) :
    pderiv (a-k) P = p k := by
  obtain ⟨x, hx, y, hy, he, rfl⟩ := hp
  have h₂ : number y (a-k) = number x (a-k) := q.complement y hy x hx
  have hδ : (number y k : R) - (number x k : R) = MvPolynomial.C (scaleDiff (label k) x y) := by
    rw [scaleDiff, map_sub, map_natCast, map_natCast]
    rfl
  rw [normalized, form, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sub,
    marked_z q.pos q.half (q.order y hy), marked_z q.pos q.half (q.order x hx), h₂,
    ← sub_mul, add_sub_add_right_eq_sub, hδ, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (diff_nonzero he), map_one, one_mul]

theorem Least.normal_coord (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s)
    (hi : k < i) (hi' : i < a) (hi'' : i ≠ a-k) :
    pderiv i (normalized (freeEntry a k) (label k) x y) =
      MvPolynomial.C (((number y i : ℚ) - number x i) / scaleDiff (label k) x y) := by
  rw [normalized, form, pderiv_mul, pderiv_C, zero_mul, zero_add, map_sub,
    marked_higher q.pos q.half (q.order y hy) hi hi' hi'',
    marked_higher q.pos q.half (q.order x hx) hi hi' hi'',
    div_eq_mul_inv, map_mul, map_sub, map_natCast, map_natCast, mul_comm]

theorem Least.normal_prime (q : Least a k s) (hp : FormOf (freeEntry a k) s (label k) P) :
    Prime P := by
  obtain ⟨x, hx, y, hy, he, rfl⟩ := hp
  have ho := q.order y hy
  have hh := q.half
  obtain ⟨i, h1, h2, h3, h4⟩ := another_count (ho.trans (q.order x hx).symm) (by omega) he
    (fun i hi => q.before i hi y hy x hx) (by rw [ho]; exact q.complement y hy x hx)
  rw [ho] at h2 h3
  exact constant_prime (div_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h4))
    (diff_nonzero he)) (q.normal_coord hx hy h1 h2 h3)

theorem Least.separated (q : Least a k s) :
    Separated (freeEntry a k) s (label k) := by
  have hh := q.half
  refine ⟨fun _ hx _ hy => q.base hx hy, fun _ => q.normal_prime,
    fun _ _ hP hQ => same_mark (q.normal_z hP) (q.normal_z hQ) (by omega), ?_⟩
  intro P hP x hx y hy he hne
  apply missing_mark (q.normal_z hP) _ (q.mixed_zero hx hy he _) (trailingCoeff_ne_zero.mpr
    (sub_ne_zero.mpr hne))
  rw [coeff_sub, map_sub, map_sub, freeEntry, marked_z2 (label_free q.pos q.half) (q.order y hy),
    marked_z2 (label_free q.pos q.half) (q.order x hx), sub_self]

/-- Read any coordinate of the normalized count difference. -/
def project (a k i : ℕ) (F : R) : ℚ :=
  if i = k then 1 else if k < i ∧ i < a ∧ i ≠ a-k then MvPolynomial.constantCoeff (pderiv i F) else 0

theorem Least.project_eq (q : Least a k s) (hx : x ∈ s) (hy : y ∈ s)
    (he : label k y ≠ label k x) (i : ℕ) :
    project a k i (normalized (freeEntry a k) (label k) x y) =
      ((number y i : ℚ) - number x i) / scaleDiff (label k) x y := by
  rw [project]
  split
  · next h =>
    subst i
    exact (div_self (diff_nonzero he)).symm
  next hk =>
    split
    · next h =>
      rw [q.normal_coord hx hy h.1 h.2.1 h.2.2, MvPolynomial.constantCoeff_C]
    next h =>
      have hz : number y i = number x i := by
        by_cases hi : i < k
        · exact q.before i hi y hy x hx
        by_cases hi' : a ≤ i
        · rw [number_eq_zero ((q.order y hy).trans_le hi'),
            number_eq_zero ((q.order x hx).trans_le hi')]
        have hc : i = a-k := by omega
        subst i
        exact q.complement y hy x hx
      rw [hz, sub_self, zero_div]

end StanleyM3.HighCol
