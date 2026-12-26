module
public import StanleyM3.Pairing.Stage

/-! Triangular coordinates as directional derivatives. An admissible
column lists the values of one and the same direction on all attachment
factors. Inversion of the triangular kernel is carried out recursively. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {t : Multiset RTree} {f g : RTree → R}

theorem low_layer (F : R) (hi : i ≤ L) : Low L (layer F i) := by
  apply low_degree
  rw [layer_pure]
  exact (natDegree_C_mul_X_pow_le ..).trans hi

theorem Low.sum {ι : Type} {S : Finset ι} {f : ι → R} (hf : ∀ i ∈ S, Low L (f i)) :
    Low L (∑ i ∈ S, f i) := by
  intro i hi
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj => hf j hj i hi

theorem Low.neg (h : Low L A) : Low L (-A) := by
  intro i hi
  rw [map_neg,h i hi,neg_zero]

def Supports (a L e : ℕ) (t : Multiset RTree) (f : RTree → R) : Prop :=
  ∃ D, Direction a L (price a L e) D ∧ ∀ z ∈ t, D z.Q = f z

namespace Supports

theorem congr (h : Supports a L e t f) (hh : ∀ z ∈ t, f z = g z) : Supports a L e t g := by
  obtain ⟨D,hd,hf⟩ := h
  exact ⟨D,hd,fun z hz => (hf z hz).trans (hh z hz)⟩

theorem zero (a L e : ℕ) (t : Multiset RTree) : Supports a L e t (fun _ => 0) :=
  ⟨0,.zero,fun _ _ => rfl⟩

theorem plus (h : Supports a L e t f) (k : Supports a L e t g) :
    Supports a L e t (fun z => f z+g z) := by
  obtain ⟨D,hd,hf⟩ := h
  obtain ⟨E,he,hg⟩ := k
  exact ⟨D+E,hd.add he,fun z hz => by rw [LinearMap.add_apply,hf z hz,hg z hz]⟩

theorem minus (h : Supports a L e t f) (k : Supports a L e t g) :
    Supports a L e t (fun z => f z-g z) := by
  obtain ⟨D,hd,hf⟩ := h
  obtain ⟨E,he,hg⟩ := k
  exact ⟨D-E,hd.sub he,fun z hz => by rw [LinearMap.sub_apply,hf z hz,hg z hz]⟩

theorem scale (h : Supports a L e t f) (ha : Low L A) :
    Supports a L e t (fun z => A*f z) := by
  obtain ⟨D,hd,hf⟩ := h
  exact ⟨A • D,hd.scale ha,fun z hz => by rw [LinearMap.smul_apply,smul_eq_mul,hf z hz]⟩

theorem sum {ι : Type} {S : Finset ι} {f : ι → RTree → R}
    (hf : ∀ i ∈ S, Supports a L e t (f i)) :
    Supports a L e t (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero a L e t
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).plus (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end Supports

def shift (e : ℕ) : R := (p 1)^e

theorem shift_pure (e : ℕ) : Pure e (shift e) := by
  rw [Pure,shift,map_pow,wt_p,pow_one,mul_pow,map_pow]

theorem shift_ne (e : ℕ) : shift e ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero _)

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem top : Direction a L (price a L e) (part a) :=
  Direction.free (by have := w.half; omega) le_rfl (by omega) w.price_a

theorem constant (ha : Low L A) : Supports a L e (l+h) (fun _ => A) :=
  ⟨A • part a,w.top.scale ha,fun z hz => by
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply,top_deriv (w.maximal z hz),mul_one]⟩

theorem free (hj : j ≤ L) (he : j < L ∨ e = 0) :
    Direction a L (price a L e) (part (a-j)) := by
  have hb := w.half
  apply Direction.free (by omega) (Nat.sub_le ..) (by omega)
  rcases hj.eq_or_lt with h|h
  · subst j; rw [price_last]; omega
  exact price_mark hb e h

theorem shift_low : Low L (shift e) := by
  apply low_degree
  rw [shift_pure]
  exact (natDegree_C_mul_X_pow_le ..).trans (w.charge.trans w.cover)

theorem last_direction : Direction a L (price a L e) (shift e • part (a-L)) := by
  have hb := w.half
  apply Direction.atom _ _ (by omega) (Nat.sub_le ..) (by omega) w.shift_low
  have hp : 1 ≤ L := w.positive.trans_le w.cover
  rw [price_last,CostLow,shift,map_pow,cost_p,price_low hb _ _ hp,pow_one,mul_pow]
  exact dvd_mul_left _ _

theorem last_column : Supports a L e (l+h) (fun z => shift e * E z L) :=
  ⟨_,w.last_direction,fun z hz => by
    rw [LinearMap.smul_apply,smul_eq_mul,part_apply,← E_eq (w.maximal z hz)]⟩

theorem raw (hj : j ≤ L) (he : j < L ∨ e = 0) :
    Supports a L e (l+h) (fun z => E z j) :=
  ⟨_,w.free hj he,fun z hz => by rw [part_apply,← E_eq (w.maximal z hz)]⟩

/-- Eliminate the earlier columns of the common unitriangular kernel. -/
theorem coordinate (hj : j ≤ L) (he : j < L ∨ e = 0) (hu : CommonUpper (l+h) j) :
    Supports a L e (l+h) (label j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨y,hy⟩ := w.exists_left
    have hy' : y ∈ l+h := Multiset.mem_add.mpr (.inl hy)
    have hh : Supports a L e (l+h) (fun z =>
        ∑ i ∈ Finset.range j, K y (j-i) * label i z) := by
      apply Supports.sum (f := fun i z => K y (j-i)*label i z)
      intro i hi
      have ht := Finset.mem_range.mp hi
      exact (ih i ht (by omega) (.inl (by omega)) (fun d hd => hu d (by omega))).scale
        (low_degree ((K_bound y _).trans (by omega)))
    apply ((w.raw hj he).minus hh).congr
    intro z hz
    have hs := hu.same hy' hz ((w.maximal y hy').trans (w.maximal z hz).symm)
    have hb := w.half
    have ho := w.maximal z hz
    have heq : E z j = ∑ i ∈ Finset.range (j+1), K y (j-i) * label i z := by
      rw [convolution z (by omega)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs.K_eq (Nat.sub_le j i) (by rw [w.maximal y hy']; omega)]
      rfl
    rw [heq,Finset.sum_range_succ,Nat.sub_self,K_zero,one_mul,add_sub_cancel_left]

theorem theta (he : k < L ∨ e = 0) :
    Supports a L e (l+h) (label k) :=
  w.coordinate w.cover he w.toGamma.upper

end Stage
end StanleyM3.Pairing

