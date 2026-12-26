module
public import StanleyM3.FiveDetails.Lift

/-! Evaluation of the leading coefficient at the moving roots. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


def eps (k j μ a : ℕ) (x y : Fin m → RTree) (i : Fin m) :=
  layer (jump a j x y i) μ * Gamma.discr x k i

theorem one_plus_ne (r : ℕ) : 1+StanleyM3.p r≠0 := by
  intro h
  have he := congrArg (pderiv r) h
  simp [StanleyM3.p] at he

variable (v₀ : Variation g x y q w j μ)
include v₀

theorem Variation.raw_value (hh : μ+k≤q) (i : Fin m) :
    markValue a k (μ+(m-1)*k) (pderiv (a-j) (core l h)) =
      (1+StanleyM3.p (a-k))^(m-1)*eps k j μ a x y i := by
  rw [← v₀.root_eq i (v₀.raw_full hh)]
  have hw := v₀.order
  have hk := g.positive
  exact (v₀.new.root_at v₀.toPoint i (r:=0) (fun _ he => by omega)
    (by omega : μ+(m-1)*k<w+0) (fun t _ => v₀.new_cross i t)
    (by omega) (v₀.least i) rfl).coeff

theorem Variation.corrected_value (hbz : b≠z) (i : Fin m) :
    markValue a k (μ+(m-1)*k+k) (adj a k j x y b z (core l h)) =
      den k x b z*((1+StanleyM3.p (a-k))^(m-1)*eps k j μ a x y i) := by
  rw [← v₀.root_eq i (v₀.precision hbz).cost]
  have hw := v₀.order
  have hs := v₀.improved hbz
  have ht := ((v₀.adjust b z).root_at v₀.toPoint i (hs i).1
    (by omega : μ+(m-1)*k+k<w+(μ+2*k+1-q)) (fun t _ => hs.cross i t)
    (by omega) (v₀.changed b z i) (by omega)).coeff
  rw [part,ht,v₀.adj_change]
  dsimp only [eps]
  rw [mul_comm (den k x b z) (jump ..),Path.layer_product_pure _ (v₀.den_pure b z),
    ite_eq_left (by omega),Nat.add_sub_cancel]
  ring

theorem Variation.some_epsilon :
    ∃ i,eps k j μ a x y i≠0 := by
  obtain ⟨i,hi⟩ := v₀.witness
  exact ⟨i,mul_ne_zero hi.2 (Gamma.discr_ne v₀.toMatching i)⟩

theorem Variation.epsilon_eq (hbz : b≠z) (i t : Fin m) :
    eps k j μ a x y i=eps k j μ a x y t :=
  mul_left_cancel₀ (pow_ne_zero _ (one_plus_ne (a-k))) (mul_left_cancel₀ (v₀.den_ne hbz)
    ((v₀.corrected_value hbz i).symm.trans (v₀.corrected_value hbz t)))

theorem Variation.indices : ∃ b z : Fin m,b≠z :=
  have hm := v₀.many
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

theorem Variation.epsilon_ne (i : Fin m) : eps k j μ a x y i≠0 := by
  obtain ⟨b,z,hbz⟩ := v₀.indices
  obtain ⟨t,ht⟩ := v₀.some_epsilon
  exact (v₀.epsilon_eq hbz i t).trans_ne ht

theorem Variation.all_start (i : Fin m) : Starts μ (jump a j x y i) :=
  ⟨v₀.least i,left_ne_zero_of_mul (v₀.epsilon_ne i)⟩

theorem Variation.first_nonzero (hbz : b≠z) :
    part (freePrice a k) (μ+(m-1)*k+k) (adj a k j x y b z (core l h))≠0 := by
  intro he
  have hh := v₀.corrected_value hbz b
  rw [markValue,he,map_zero] at hh
  exact (mul_ne_zero (v₀.den_ne hbz) (mul_ne_zero (pow_ne_zero _ (one_plus_ne (a-k)))
    (v₀.epsilon_ne b))) hh.symm

end StanleyM3.FiveDetails
