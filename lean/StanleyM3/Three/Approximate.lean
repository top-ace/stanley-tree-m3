module
public import StanleyM3.Three.Quiet

/-! A normalized column may be computed to a shorter precision up
to a common series with nonzero constant coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g f' g' : RTree → R[X]} {P : R[X]}

def Near (l h : Multiset RTree) (n : ℕ) (f g : RTree → R[X]) : Prop :=
  ∀ x ∈ l+h, X^n ∣ f x - g x

namespace Near

theorem refl (l h : Multiset RTree) (n : ℕ) (f : RTree → R[X]) : Near l h n f f :=
  fun _ _ => by rw [sub_self];exact dvd_zero _

theorem symm (he : Near l h n f g) : Near l h n g f := by
  intro z hz
  rw [← neg_sub]
  exact dvd_neg.mpr (he z hz)

theorem trans (he : Near l h n f g) (hg : Near l h n g f') : Near l h n f f' := by
  intro z hz
  rw [← sub_add_sub_cancel (f z) (g z) (f' z)]
  exact dvd_add (he z hz) (hg z hz)

theorem mul (he : Near l h n f g) (he' : Near l h n f' g') :
    Near l h n (fun z => f z*f' z) (fun z => g z*g' z) := by
  intro z hz
  rw [show f z*f' z-g z*g' z = (f z-g z)*f' z+g z*(f' z-g' z) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (he z hz) _) (dvd_mul_of_dvd_right (he' z hz) _)

theorem signed (he : Near l h n f g) (hz : X^n ∣ bracket l h g) :
    X^n ∣ bracket l h f := by
  have hd (v : Multiset RTree) (hs : ∀ z ∈ v, z ∈ l+h) :
      X^n ∣ (v.map fun z => f z - g z).sum := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons x v ih =>
      rw [Multiset.map_cons,Multiset.sum_cons]
      exact dvd_add (he x (hs _ (Multiset.mem_cons_self ..)))
        (ih fun _ hx => hs _ (Multiset.mem_cons_of_mem hx))
  have hh : X^n ∣ bracket l h (fun z => f z - g z) :=
    dvd_sub (hd l (fun _ hm => Multiset.mem_add.mpr (.inl hm)))
      (hd h (fun _ hm => Multiset.mem_add.mpr (.inr hm)))
  rw [bracket_minus] at hh
  simpa only [sub_add_cancel] using dvd_add hh hz

end Near

def Measured (a k n : ℕ) (l h : Multiset RTree) (f : RTree → R[X]) : Prop :=
  ∃ c : R[X], c.coeff 0 ≠ 0 ∧ ∃ g, Observable a k l h g ∧ Near l h n (fun z => c*f z) g

namespace Measured
variable (q : Alpha a m s c k l h u v)
include q

theorem first (hf : Measured a k n l h f) (hn : n ≤ k) :
    X^n ∣ bracket l h f := by
  obtain ⟨C,hc,g,hg,he⟩ := hf
  have hh := he.signed ((pow_dvd_pow (X:R[X]) hn).trans (hg.first q))
  rw [bracket_mul,mul_comm] at hh
  exact cancel_cost hc hh

theorem joint (hf : Measured a k n l h f) (hg : Measured a k n l h g) (hn : n ≤ k) :
    X^n ∣ bracket l h (fun z => f z*g z) := by
  obtain ⟨C,hc,F,hF,he⟩ := hf
  obtain ⟨D,hd,G,hG,he'⟩ := hg
  have hh := (he.mul he').signed ((pow_dvd_pow (X:R[X]) hn).trans (hF.joint q hG))
  rw [show (fun z => C*f z*(D*g z)) = fun z => C*D*(f z*g z) from
    funext fun _ => mul_mul_mul_comm _ _ _ _,bracket_mul,mul_comm (C*D)] at hh
  apply cancel_cost _ hh
  rw [Obstruction.mul_0]
  exact mul_ne_zero hc hd

theorem square (hf : Measured a k n l h f) (hn : n ≤ k) :
    X^n ∣ bracket l h (fun z => f z^2) := by
  simpa only [sq] using hf.joint q hf hn

end Measured
end StanleyM3.Three

