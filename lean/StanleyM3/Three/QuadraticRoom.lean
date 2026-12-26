module
public import StanleyM3.Three.ForcedMoments

/-! The shifted placements require a genuinely varying quadratic.
If the quadratic were common, its third mixed moment would vanish. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

open Finset
namespace Frame
variable (H : Frame P e r z)
include H

theorem common_double (C : Change P e σ) (ha : a < 2*r+σ) :
    Common (l+h) (Disjoint.mix r r) := by
  intro x hx y hy
  have := C.high
  have := C.pos
  exact H.mixed_equal hy hx H.band.mem H.band.mem (by omega : σ ≤ e) (C.before _ hy _ hx)
    (by omega)

theorem common_moment (V : Stripped q r z (Icc r a) x w t G N)
    (C : Change P e σ) (ha : a < 2*r+σ) (hi : i ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => Disjoint.mix r r x * deriv i x) := by
  have hx : x ∈ l+h := by simp [V.left]
  rw [bracket_eq (g := fun y => Disjoint.mix r r x * deriv i y)
    (fun y hy => by rw [H.common_double C ha y hy x hx]),bracket_mul]
  exact dvd_mul_of_dvd_right (V.force_slope hi) _

theorem off_room (V : OffCase q r z (Icc r a) x w G N δ) (C : Change P e σ)
    (hz : clearMarks (N 0) = 0) : 2*r+σ ≤ a := by
  by_contra! ha
  have hm := H.common_moment V.toStripped C ha V.mem
  have he := full_extraction (fun _ => V.above) V.mem V.second_row.coeff
  change (geom (pd r 3 (sqSum l h))).coeff w =
    ((3 : ℕ).factorial : ℚ[X])*clearMarks (secondHead a l h (Icc r a) N) at he
  have hv : clearMarks (N 2) = 0 := by rw [V.weight (by decide : 2*(3-2)<3),map_zero]
  rw [triple_single q V.triple (by have := V.big;omega),← map_ofNat Polynomial.C 6,
    coeff_C_mul,X_pow_dvd_iff.mp hm w (by omega),mul_zero,clear_second hv,(V.second hz).1] at he
  exact V.ne (by norm_num [Nat.factorial] at he;simpa using he)

theorem on_room (V : OnCase q r z (Icc r a) x w G N δ) (C : Change P e σ)
    (hz : read z (N 0) = 0) : 2*r+σ ≤ a := by
  by_contra! ha
  have hm := H.common_moment V.toStripped C ha V.prev
  have he := (V.force_three V.mem V.mem).2
  rw [X_pow_dvd_iff.mp hm w (by omega),ite_eq_left ⟨rfl,rfl⟩,(V.shifted hz).1,
    mul_neg,neg_neg] at he
  exact V.ne ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))

end Frame

end StanleyM3.Three

