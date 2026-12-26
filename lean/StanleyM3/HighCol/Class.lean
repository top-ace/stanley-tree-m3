module
public import StanleyM3.HighCol.Pole

/-! A distinguished class of rows with positive inter-class scales.
The scales may vary among the outside entries. The same argument therefore
applies to a binary indicator and to the least class of a count column. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {T : α → Prop} {scale : α → ℚ} {w : ℕ} {P Q : R}

def form (f : α → R[X]) (scale : α → ℚ) (x y : α) : R :=
  MvPolynomial.C (scale y)⁻¹ * ((f y).coeff 1 - (f x).coeff 1)

def Between (f : α → R[X]) (s : Multiset α) (T : α → Prop) (scale : α → ℚ) (P : R) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, T x ∧ ¬T y ∧ P = form f scale x y

structure Extremal (f : α → R[X]) (s : Multiset α) (T : α → Prop) (scale : α → ℚ) : Prop where
  base : ∀ x ∈ s, ∀ y ∈ s, (f x).coeff 0 = (f y).coeff 0
  pos : ∀ y ∈ s, ¬T y → 0 < scale y
  prime : ∀ P, Between f s T scale P → Prime P
  identify : ∀ P Q, Between f s T scale P → Between f s T scale Q → P ∣ Q → P = Q
  regular : ∀ P, Between f s T scale P → ∀ x ∈ s, ∀ y ∈ s, T x → T y →
    f y ≠ f x → ¬P ∣ (f y-f x).trailingCoeff

theorem form_eq (f : α → R[X]) (x : α) (hp : 0 < scale y) :
    MvPolynomial.C (scale y) * form f scale x y = (f y).coeff 1 - (f x).coeff 1 := by
  rw [form, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp.ne', map_one, one_mul]

theorem Extremal.hit (a : Extremal f s T scale)
    (hx : x ∈ s) (hy : y ∈ s) (_ht : T x) (hn : ¬T y) :
    At (f y-f x) 1 (MvPolynomial.C (scale y) * form f scale x y) := by
  rw [form_eq f x (a.pos y hy hn), ← coeff_sub]
  exact at_one (by rw [coeff_sub, a.base x hx y hy, sub_self])

theorem Extremal.hit_iff (a : Extremal f s T scale) (hP : Between f s T scale P)
    (hx : x ∈ s) (hy : y ∈ s) (ht : T x) (he : f y ≠ f x) :
    P ∣ (f y-f x).trailingCoeff ↔ ¬T y ∧ P = form f scale x y := by
  by_cases hn : T y
  · exact iff_of_false (a.regular P hP x hx y hy ht hn he) (fun h => h.1 hn)
  have hQ : Between f s T scale (form f scale x y) := ⟨x, hx, y, hy, ht, hn, rfl⟩
  have hc := a.pos y hy hn
  rw [(a.hit hx hy ht hn).trail (mul_ne_zero (scalar_unit hc).ne_zero (a.prime _ hQ).ne_zero)]
  constructor
  · intro hd
    exact ⟨hn, a.identify _ _ hP hQ (((a.prime _ hP).dvd_mul.mp hd).resolve_left
      (prime_scalar hc (a.prime _ hP)))⟩
  rintro ⟨_, rfl⟩
  exact dvd_mul_left _ _

theorem Rows.transfer (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hx : x ∈ l) (hz : z ∈ l) (h1 : T x) (h2 : T z) (hy : y ∈ h) (hn : ¬T y) :
    ∃ u ∈ h, ¬T u ∧ form f scale x y = form f scale z u := by
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hy' : y ∈ l+h := Multiset.mem_add.mpr (.inr hy)
  have hz' : z ∈ l+h := Multiset.mem_add.mpr (.inl hz)
  have hP : Between f (l+h) T scale (form f scale x y) := ⟨x, hx', y, hy', h1, hn, rfl⟩
  have hp := a.prime _ hP
  have hd : form f scale x y ∣ (cross f h x).trailingCoeff := by
    exact (prime_cross_iff hp).mpr
      ⟨y, hy, (a.hit_iff hP hx' hy' h1 (q.separate hx hy)).mpr ⟨hn, rfl⟩⟩
  rw [q.common x hx z hz] at hd
  obtain ⟨u, hu, hh⟩ := (prime_cross_iff hp).mp hd
  exact ⟨u, hu, (a.hit_iff hP hz' (Multiset.mem_add.mpr (.inr hu)) h2 (q.separate hz hu)).mp hh⟩

/-- A finite nonempty set cannot have a strict successor for each member. -/
theorem no_successors (S : Multiset α) (R : α → α → Prop) (ht : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (hi : ∀ x, ¬R x x) (hs : ∀ x ∈ S, ∃ y ∈ S, R x y) : S = 0 := by
  induction S using Multiset.induction_on with
  | empty => rfl
  | @cons x S ih =>
    obtain ⟨y, hy, h⟩ := hs x (Multiset.mem_cons_self ..)
    have hy' := (Multiset.mem_cons.mp hy).resolve_left (fun e => hi x (by rwa [e] at h))
    have he : S = 0 := by
      apply ih
      intro z hz
      obtain ⟨u, hu, hu'⟩ := hs z (Multiset.mem_cons_of_mem hz)
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · exact ⟨y, hy', ht hu' h⟩
      exact ⟨u, hu, hu'⟩
    simp [he] at hy'

end StanleyM3.HighCol
