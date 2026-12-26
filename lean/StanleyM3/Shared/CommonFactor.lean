module
public import StanleyM3.Shared.Singleton

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open Polynomial.Bivariate
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

def shear (g : Data a m s k l h u) (φ : Z →+* K) :=
  -(C X * (colB (extend φ) a k g.base).map C)
def corrected (g : Data a m s k l h u) (φ : Z →+* K) (x : RTree) :=
  colB (extend φ) a k x-colB (extend φ) a k g.base

theorem shear_product (g : Data a m s k l h u) (φ : Z →+* K) (t : Multiset RTree) :
    atLine (shear g φ) (plane (readout (extend φ) ∘ Q)
      (readout (extend φ) ∘ slope (a-k)) t) = swap (lin (atom φ) (corrected g φ) t) := by
  rw [atLine_plane,lin_swap,show readout (extend φ) ∘ Q = atom φ from funext (extend_Q φ)]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun y _ => ?_)
  rw [shear,← sub_eq_add_neg,incline_sub_zero];rfl

theorem corrected_entry (g : Data a m s k l h u) (φ : Z →+* K) (t : Multiset RTree)
    (ht : ∀ x ∈ t, x ∈ l+h) (j : ℕ) :
    (lin (atom φ) (corrected g φ) t).coeff j =
      (C (φ g.G)*X^k)^j*(pencil φ g.beta t).coeff j := by
  have hv (x) (hx : x ∈ t) : (1:K[X])*corrected g φ x =
      C (φ g.G)*X^k*C (φ (g.beta x)) := by
    rw [one_mul,corrected,colB_diff g φ (ht x hx) (by simp [g.mem]),g.base_zero,map_zero,sub_zero]
  simpa only [pencil,one_pow,one_mul] using lin_scale (atom φ) hv j

theorem shear_entry (g : Data a m s k l h u) (φ : Z →+* K) (n j : ℕ) :
    ((atLine (shear g φ) (raw (extend φ) a k l h)).coeff (n+k*j)).coeff j =
      (φ g.G)^j*((grid φ g.beta l h).coeff n |>.coeff j).coeff 0 := by
  rw [raw,map_sub,shear_product,shear_product,coeff_sub,coeff_sub,swap_entry,swap_entry,
    corrected_entry _ _ _ (fun _ h => by simp [h]),corrected_entry _ _ _ (fun _ h => by simp [h]),
    ← coeff_sub,← mul_sub,mul_pow,← map_pow,← pow_mul,mul_right_comm,
    coeff_mul_X_pow,coeff_C_mul,grid_base,residual,coeff_sub,coeff_sub,coeff_sub]

theorem Collision.common_factor (p : Collision g φ z) : z ∣ g.G := by
  obtain ⟨n,j,w⟩ := p.initial_layer
  have hd := map_dvd (atLine (shear g φ)) w.raw_low
  rw [map_pow,atLine_t] at hd
  have hi : n+k*j < n+(m-1)*k := by
    rw [mul_comm k]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by have := w.one_pair.1;omega) g.positive) _
  have hz := congrArg (fun P : K[X] => P.coeff j) (X_pow_dvd_iff.mp hd _ hi)
  obtain ⟨c,hc,he⟩ := w.shape
  change ((atLine (shear g φ) (raw (extend φ) a k l h)).coeff (n+k*j)).coeff j = _ at hz
  rw [shear_entry] at hz
  change (φ g.G)^j*(g.leading φ n j).coeff 0 = (0:K[X]).coeff j at hz
  rw [he,coeff_mul_C,coeff_add,coeff_X_zero,add_zero,coeff_one,ite_eq_left rfl,one_mul,coeff_zero] at hz
  rw [← p.zero_iff]
  exact by_contra fun h => mul_ne_zero (pow_ne_zero j h) hc hz


theorem Data.onepair (g : Data a m s k l h u) :
    4 ≤ m ∧ Segment g k ∧ ¬ Segment g ((m-2)*k) ∧ ¬ Window g 0 := by
  obtain ⟨K,hK,h0,φ,z,p⟩ := g.collision
  obtain ⟨n,j,w⟩ := p.initial_layer
  exact ⟨w.four,w.start_segment,w.endpoint,fun h => by simpa using w.strict_loss h⟩

theorem Data.parity_factor (g : Data a m s k l h u) :
    ∃ z, EvenPrime z ∧ z ∣ g.G ∧ ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ z ∣ g.beta x-g.beta y := by
  obtain ⟨K,hK,h0,φ,z,p⟩ := g.collision
  obtain ⟨x,hx,y,hy,hne,he⟩ := p.repeat_label
  exact ⟨z,p.toEvenPrime,p.common_factor,x,hx,y,hy,hne,(p.zero_iff _).mp (by rw [map_sub,he,sub_self])⟩

end StanleyM3.Shared
