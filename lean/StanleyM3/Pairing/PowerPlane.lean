module
public import StanleyM3.Pairing.Convolve

/-! Extract one new coefficient from a power of a column. Terms involving
only earlier coefficients are evaluations of polynomials of degree at
most the number of factors. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

namespace Deck

def series (D : Deck m l h) (f : RTree → R) (k q i : ℕ) :=
  D.level (fun z => f z^q) (q*k+i)

theorem series_one (D : Deck m l h) (f : RTree → R) (k i : ℕ) :
    D.series f k 1 i = D.level f (k+i) := by simp [series]

end Deck

namespace Probe
variable (p : Probe a m s k L e l h u ε f g) (D : Deck m l h)
include p

theorem leading_power (q : ℕ) : D.level (fun z => f z^q) (q*k) = D.col g ^ q := by
  rw [D.level_top (f := fun z => f z^q) (g := fun z => g z^q)
    (fun z hz => weight_power (p.lead z hz) q)]
  exact map_pow D.col g q

theorem power_next (q i : ℕ) :
    D.series f k (q+1) i =
      ∑ j ∈ range (i+1), D.level f (k+j)*D.series f k q (i-j) := by
  unfold Deck.series
  rw [Nat.succ_mul,Nat.add_comm (q*k) k,
    show (fun z => f z^(q+1)) = (fun z => f z*(f z)^q) from funext fun _ => pow_succ' _ _]
  exact D.convolve (fun z hz => (p.lead z hz).low)
    (fun z hz => (weight_power (p.lead z hz) q).low) i

theorem power_tests (hv : ∀ i < t, D.level f (k+i) ∈ affinePlane (D.col (label k)) (D.col g))
    (q : ℕ) (hi : i < t) :
    D.series f k q i ∈ tests (D.col (label k)) (D.col g) q := by
  induction q generalizing i with
  | zero =>
    have he : D.series f k 0 i = emb (layer 1 i) • (1:Vec Fr m) := by
      simp only [Deck.series,pow_zero,zero_mul,zero_add,Deck.level]
      exact D.col_const _
    rw [he]
    apply Submodule.smul_mem
    simpa using test_monomial (D.col (label k)) (D.col g) (show 0+0 ≤ 0 by omega)
  | succ q ih =>
    rw [p.power_next D]
    apply Submodule.sum_mem
    intro j hj
    have := mem_range.mp hj
    rw [Nat.add_comm q 1]
    exact test_product (plane_tests _ _ (hv j (by omega))) (ih (by omega))

theorem isolate_power (ht : 0 < t)
    (hv : ∀ i < t, D.level f (k+i) ∈ affinePlane (D.col (label k)) (D.col g))
    (q : ℕ) :
    ∃ B ∈ tests (D.col (label k)) (D.col g) (q+1),
      D.series f k (q+1) t = (q+1) • ((D.col g)^q * D.level f (k+t)) + B := by
  induction q with
  | zero =>
    refine ⟨0,zero_mem _,?_⟩
    rw [Deck.series_one,pow_zero,one_mul,zero_add,one_smul,add_zero]
  | succ q ih =>
    obtain ⟨B,hB,he⟩ := ih
    let S := ∑ j ∈ Ico 1 t, D.level f (k+j) * D.series f k (q+1) (t-j)
    have hg := plane_tests _ _ (second_plane (D.col (label k)) (D.col g))
    have hS : S ∈ tests (D.col (label k)) (D.col g) (q+1+1) := by
      rw [Nat.add_comm (q+1) 1]
      apply Submodule.sum_mem
      intro j hj
      obtain ⟨hp,hl⟩ := mem_Ico.mp hj
      exact test_product (plane_tests _ _ (hv _ hl)) (p.power_tests D hv (q+1) (by omega))
    refine ⟨B*D.col g + S,add_mem (test_product hB hg) hS,?_⟩
    have hz : D.series f k (q+1) 0 = D.col g ^ (q+1) := by
      exact p.leading_power D _
    rw [p.power_next D,sum_range_succ,sum_range_eq_add_Ico _ ht,
      Nat.add_zero,Nat.sub_zero,Nat.sub_self,hz,D.level_top p.lead,he]
    change _ + S + _ = _
    simp only [nsmul_eq_mul,Nat.cast_succ,pow_succ]
    ring

theorem affine_layer (hu : Unmatched a m s k l h u) (hm : m ≤ 4)
    (hn : D.col g ∉ affineLine (D.col (label k))) (ht : t < k) :
    D.level f (k+t) ∈ affinePlane (D.col (label k)) (D.col g) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases hz : t = 0
    · rw [hz,Nat.add_zero,D.level_top p.lead]
      exact second_plane _ _
    have hv := p.vanishing D
    rw [plane_criterion p.three hm (D.apart hu) hv hn]
    intro i j hij
    have hle : i+(j+1)+1 ≤ m := by have := p.three;omega
    have hp : i*k+((j+1)*k+t) < m*k := by
      have hh := Nat.mul_le_mul_right k hle
      rw [Nat.succ_mul,Nat.add_mul] at hh
      omega
    have he := p.power_level D i (j+1) hp
    obtain ⟨B,hB,heq⟩ := p.isolate_power D (Nat.pos_of_ne_zero hz)
      (fun r hr => ih r hr (hr.trans ht)) j
    have hb : contrast Fr m (D.col (label k)^i * B) = 0 := by
      apply hv.zero
      apply tests_mono (show i+(j+1) ≤ m-1 by omega)
      apply test_product _ hB
      simpa using test_monomial (D.col (label k)) (D.col g) (show i+0 ≤ i by omega)
    change contrast Fr m (D.col (label k)^i * D.series f k (j+1) t) = 0 at he
    rw [heq,mul_add,mul_smul_comm,← mul_assoc,map_add,hb,add_zero,map_nsmul,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end Probe
end StanleyM3.Pairing

