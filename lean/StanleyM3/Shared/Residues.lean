module
public import StanleyM3.Shared.Parity

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z}

/-- A field quotient with a homogeneous, even-key kernel. -/
structure Fiber (φ : Z →+* K) (z : Z) : Prop extends EvenPrime z where
  zero_iff : ∀ b, φ b = 0 ↔ z ∣ b

theorem EvenPrime.fiber (p : EvenPrime z) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : Z →+* K), Fiber φ z := by
  let I := Ideal.span {z}
  let _ : I.IsPrime := (Ideal.span_singleton_prime p.prime.ne_zero).mpr p.prime
  let K := FractionRing (Z ⧸ I)
  let φ := (algebraMap (Z ⧸ I) K).comp (Ideal.Quotient.mk I)
  have e (b : Z) : φ b = 0 ↔ z ∣ b := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  refine ⟨K,inferInstance,⟨?_⟩,φ,p,e⟩
  intro a b he
  by_contra h
  apply avoid_constants p.prime p.no_const ((a:ℤ)-b) (sub_ne_zero.mpr (by omega))
  rw [← e,map_sub,map_natCast,map_natCast,map_sub,map_natCast,map_natCast,sub_eq_zero]
  exact he

namespace Fiber
variable (p : Fiber φ z)
include p

theorem identify (he : x.order = y.order) (hv : φ (Pz x) = φ (Pz y)) : x = y := by
  by_contra hn
  apply p.distinguishes hn he
  rw [← embed_P,← embed_P,← map_sub]
  exact map_dvd _ ((p.zero_iff _).mp (by rw [map_sub,hv,sub_self]))

theorem separate (g : Data a m s k l h u) (hx : x ∈ l) (hy : y ∈ h) :
    ¬ X^a ∣ atom φ x - atom φ y := by
  intro hd
  have he := (g.left x hx).trans (g.right y hy).symm
  apply g.separate hx hy
  apply p.identify he
  have hh : series φ (Pz x) = series φ (Pz y) := by
    ext i : 2
    by_cases hi : i < a
    · have h := X_pow_dvd_iff.mp hd i hi
      rw [coeff_sub,sub_eq_zero,atom_coeff φ (g.left x hx) hi,atom_coeff φ (g.right y hy) hi] at h
      rw [series_coeff,series_coeff,weight_Pz,weight_Pz];exact h
    have small (x : RTree) (hx : x.order = a) : (series φ (Pz x)).coeff i = 0 := by
      rw [series_coeff]
      have hh := sum_degree (l:={x}) (fun y hy => by rw [Multiset.mem_singleton.mp hy];exact hx) g.pos
      rw [Multiset.map_singleton,Multiset.sum_singleton] at hh
      rw [coeff_eq_zero_of_natDegree_lt (hh.trans_le (le_of_not_gt hi)),map_zero]
    rw [small x (g.left _ hx),small y (g.right _ hy)]
  have hh' := congrArg (eval (φ 1)) hh
  change eval (φ 1) ((weight (Pz x)).map φ) = eval (φ 1) ((weight (Pz y)).map φ) at hh'
  rwa [eval_map_apply,eval_map_apply,weight_one,weight_one] at hh'

end Fiber

structure Collision (g : Data a m s k l h u) (φ : Z →+* K) (z : Z) : Prop extends Fiber φ z where
  varies : ¬Common l (fun x => φ (g.beta x))
  repeat_label : ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ φ (g.beta x) = φ (g.beta y)

theorem Data.collision (g : Data a m s k l h u) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : Z →+* K) (z : Z), Collision g φ z := by
  obtain ⟨z,hz,x,hx,y,hy,hn,hd⟩ := g.parity
  obtain ⟨K,h,h',φ,e⟩ := hz.fiber
  refine ⟨K,h,h',φ,z,e,g.not_constant φ hz.prime.not_isUnit (fun b => (e.zero_iff b).mp),x,hx,y,hy,hn,?_⟩
  rwa [← sub_eq_zero,← map_sub,e.zero_iff]

end StanleyM3.Shared
