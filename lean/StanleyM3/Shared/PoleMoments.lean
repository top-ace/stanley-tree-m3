module
public import StanleyM3.Shared.NegativeBinomial

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem vandermonde {T : Finset K} {f : K → K}
    (h : ∀ i < T.card, ∑ b ∈ T, f b * b^i = 0) : ∀ b ∈ T, f b = 0 := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.card_insert_of_notMem hx] at h
    have ht (i) (hi : i < T.card) : ∑ b ∈ T, (f b*(b-x))*b^i = 0 := by
      have hs := h (i+1) (by omega)
      have hr := h i (by omega)
      rw [Finset.sum_insert hx] at hs hr
      calc
        _ = (∑ b ∈ T, f b * b^(i+1)) - x*(∑ b ∈ T, f b * b^i) := by
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by linear_combination hs - x*hr
    have hf (b) (hb : b ∈ T) : f b = 0 :=
      (mul_eq_zero.mp (ih ht b hb)).resolve_right (sub_ne_zero.mpr (ne_of_mem_of_not_mem hb hx))
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · have h₀ := h 0 (by omega)
      rwa [Finset.sum_insert hx,Finset.sum_eq_zero (fun y hy => by rw [hf y hy,zero_mul]),
        pow_zero,mul_one,add_zero] at h₀
    exact hf _ hb

def active (T : Finset K) (f : K → K) := T.filter (fun b => f b ≠ 0)

theorem min_support {T : Finset K} {f : K → K}
    (h : ∀ i < j, ∑ b ∈ T, f b * b^i = 0) {b : K} (hb : b ∈ T) (hn : f b ≠ 0) :
    j < (active T f).card := by
  by_contra! he
  apply hn
  refine vandermonde (T:=active T f) (f:=f) ?_ b (Finset.mem_filter.mpr ⟨hb,hn⟩)
  intro i hi
  rw [← h i (hi.trans_le he)]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro y hy hy'
  rw [not_not.mp (fun hn => hy' (Finset.mem_filter.mpr ⟨hy,hn⟩)),zero_mul]

variable [CharZero K]

theorem First.moments (w : First g φ n) (hd : d ≤ m) (hp : 0 < d) :
    (∀ i < j, ((dilate ((grid φ g.beta l h).coeff n)).coeff (m-d)).coeff i = 0) ↔
    (∀ i < j, ∑ b ∈ g.colors φ, g.pole φ n d b * b^i = 0) := by
  let H := (dilate ((grid φ g.beta l h).coeff n)).coeff (m-d)
  have hcoeff (i : ℕ) : H.coeff i = PowerSeries.coeff i (H : PowerSeries K) :=
    (Polynomial.coeff_coe _ _).symm
  change (∀ i < j, H.coeff i = 0) ↔ _
  simp_rw [hcoeff]
  unfold H
  rw [w.ps hd,ps_cancel _ _ (g.base_unit φ)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  simp only [map_sum,PowerSeries.coeff_C_mul,recip_coeff _ hp,← mul_assoc,← Finset.sum_mul]
  have hn : ((d-1+i).choose (d-1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [mul_eq_zero,or_iff_left hn,mul_eq_zero,or_iff_left (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))]

theorem First.forces_support (w : First g φ n)
    (hzero : ∀ i < j, ((grid φ g.beta l h).coeff n).coeff i = 0) {b : K}
    (hb : b ∈ g.colors φ) (hn : g.pole φ n d b ≠ 0) :
    j < (active (g.colors φ) (g.pole φ n d)).card := by
  have hh := g.pole_pos φ hn
  apply min_support _ hb hn
  apply (w.moments (hh.2.trans (g.count_le φ hb)) hh.1).mp
  intro i hi
  rw [dilate_entry,hzero i hi,map_zero,zero_mul,coeff_zero]

end StanleyM3.Shared
