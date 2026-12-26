module
public import StanleyM3.Shared.PoleMoments

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

def Data.leading (g : Data a m s k l h u) (φ : Z →+* K) (n j : ℕ) :=
  ((grid φ g.beta l h).coeff n).coeff j

structure Initial (g : Data a m s k l h u) (φ : Z →+* K) (z : Z) (n j : ℕ) : Prop
    extends First g φ n, Collision g φ z where
  vanishing : ∀ i < j, g.leading φ n i = 0
  initial : g.leading φ n j ≠ 0

omit [CharZero K] in
theorem First.some_pole (w : First g φ n) :
    ∃ (b : K) (d : ℕ), b ∈ g.colors φ ∧ g.pole φ n d b ≠ 0 := by
  obtain ⟨b,hb,hn⟩ := w.nonzero
  obtain ⟨i,hi⟩ : ∃ i, (g.row φ n b).coeff i ≠ 0 := by
    by_contra! h
    apply hn
    ext i : 2
    rw [h,coeff_zero]
  have h := lt_of_not_ge (fun e => hi (g.row_small _ _ e))
  refine ⟨b,g.count φ b-i,hb,?_⟩
  rwa [Data.pole,ite_eq_left (by omega),Nat.sub_sub_self h.le]

theorem Collision.initial_layer (p : Collision g φ z) : ∃ n j, Initial g φ z n j := by
  obtain ⟨n,w⟩ := p.first
  obtain ⟨b,d,hb,hn⟩ := w.some_pole
  have hex : ∃ j, g.leading φ n j ≠ 0 := by
    by_contra! he
    have hh := w.forces_support (j:=(g.colors φ).card) (fun i _ => he i) hb hn
    exact hh.not_ge (Finset.card_le_card (Finset.filter_subset ..))
  exact ⟨n,Nat.find hex,w,p,fun i hi => not_not.mp (Nat.find_min hex hi),Nat.find_spec hex⟩

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem short_index : j < (g.colors φ).card := by
  obtain ⟨b,d,hb,hn⟩ := w.some_pole
  exact (w.forces_support w.vanishing hb hn).trans_le
    (Finset.card_le_card (Finset.filter_subset ..))

theorem upper_index : j ≤ m-2 := by
  have := w.short_index
  have := w.few
  omega

theorem pole_budget {b : K} (hb : b ∈ g.colors φ) (hn : g.pole φ n d b ≠ 0) :
    (g.colors φ).card + (j+1)*(d-1) ≤ m := by
  let T := g.colors φ
  let B := active T (g.pole φ n d)
  have hB : B ⊆ T := Finset.filter_subset ..
  have hc : (j+1)*(d-1) ≤ ∑ x ∈ T, (g.count φ x-1) := by
    calc
      _ ≤ B.card * (d-1) := Nat.mul_le_mul_right _ (w.forces_support w.vanishing hb hn)
      _ = ∑ _x ∈ B, (d-1) := by simp
      _ ≤ ∑ x ∈ B, (g.count φ x-1) := Finset.sum_le_sum (fun x hx =>
          Nat.sub_le_sub_right (g.pole_pos φ (Finset.mem_filter.mp hx).2).2 1)
      _ ≤ _ := Finset.sum_le_sum_of_subset hB
  calc
    _ ≤ T.card + ∑ x ∈ T, (g.count φ x-1) := Nat.add_le_add_left hc _
    _ = ∑ x ∈ T, g.count φ x := by
      rw [show T.card = ∑ _ ∈ T, 1 from by simp,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => by have := g.count_pos φ hx;omega
    _ = m := g.count_total φ

theorem bound_pole {b : K} (hb : b ∈ g.colors φ) (hn : g.pole φ n d b ≠ 0) :
    j+d < m := by
  have hp := (g.pole_pos φ hn).1
  have ht := w.pole_budget hb hn
  have hf := w.few
  have hg := w.many
  have hl := w.short_index
  cases j with
  | zero => rw [zero_add,one_mul] at ht;omega
  | succ j =>
    by_cases he : d=1
    · omega
    rw [Nat.succ_mul] at ht
    have := Nat.mul_le_mul_left (j+1) (show 1 ≤ d-1 by omega)
    rw [Nat.mul_one] at this
    omega

omit [CharZero K] in
theorem vanished (hi : i ≤ m) (hh : ∀ b ∈ g.colors φ, g.pole φ n (m-i) b = 0) :
    (dilate ((grid φ g.beta l h).coeff n)).coeff i = 0 := by
  have he := w.dilated (show m-i ≤ m by omega)
  rw [Nat.sub_sub_self hi] at he
  exact he.trans (Finset.sum_eq_zero fun b hb => by rw [hh _ hb,map_zero,zero_mul])

theorem root : (taylor (-1) (g.leading φ n j)).coeff 0 = 0 := by
  have hv := w.vanished (show j ≤ m by have := w.upper_index;omega)
    (fun b hb => by_contra fun hn => by have := w.bound_pole hb hn;omega)
  have e := congrArg (fun P : K[X] => P.coeff j) hv
  simp only [dilate_entry,coeff_mul_X_pow',le_refl,ite_true,Nat.sub_self,coeff_zero] at e
  exact e

end Initial

end StanleyM3.Shared
