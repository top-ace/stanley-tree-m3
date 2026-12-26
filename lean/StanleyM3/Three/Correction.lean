module
public import StanleyM3.Three.Previous

/-! The normalized corrected column has leading term α. At weight
h its sole uncontrolled term is α². -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {W : Space} {T : RTree → R[X]}

def reach (p : Record q) := min (p.d-p.raw) p.raw
def probe (p : Record q) (G : R) := columnAt p.raw (corrected p G)
def residue (p : Record q) (D : Deck 3 l h) := D.col p.α
def noise (p : Record q) (G : R) (D : Deck 3 l h) (i : ℕ) :=
  D.level (fun x => G * errorMark p x) (p.raw+i)

theorem reach_pos (p : Record q) : 0 < reach p :=
  lt_min (Nat.sub_pos_of_lt p.raw_lt) p.raw_pos

theorem reach_le (p : Record q) : reach p ≤ p.raw := min_le_right ..

theorem noise_zero (p : Record q) (G : R) (D : Deck 3 l h) (hi : p.raw+i < p.d) :
    noise p G D i = 0 :=
  D.level_low (fun _ hx => (mark_error p hx).vanish_right G) hi

theorem varying_residue (p : Record q) (D : Deck 3 l h) : Nonconstant (residue p D) :=
  fun _ he => p.raw_change (D.common_of_col he)

theorem route_constant (tr : Trail q true p) (D : Deck 3 l h) (hi : i < p.raw) :
    ∃ c : Fr, D.level (routeProduct p.b) i = c • (1:V) :=
  Same.scalar (n := p.raw) (fun _ hx _ hy => route_agree tr hx hy) D hi

theorem route_residue (tr : Trail q true p) (D : Deck 3 l h) :
    ∃ c : Fr, D.level (routeProduct p.b) p.raw = residue p D + c • (1:V) := by
  have hc : Common (l+h) (fun x => layer (routeProduct p.b x) p.raw - p.α x) := by
    intro x hx y hy
    linear_combination route_lead tr hx hy
  obtain ⟨c,he⟩ := D.col_common hc
  refine ⟨c,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  exact (map_sub D.col (fun x => layer (routeProduct p.b x) p.raw) p.α).symm.trans he

namespace Quiet
variable (w : Quiet p G)
include w

theorem probe_level (D : Deck 3 l h) (hi : i < p.d) :
    track D (probe p G) i =
    residue p D * D.level (routeProduct p.b) i + noise p G D i := by
  rw [probe,track_level,D.level_congr (fun z hz => w.expansion hz) (by omega),
    D.level_add,show (fun x => routeProduct p.b x * p.α x) =
    (fun x => p.α x * routeProduct p.b x) from funext fun _ => mul_comm ..,
    D.level_pure (f := p.α) (fun x _ => alpha_weight p x)]
  rfl

theorem probe_zero (D : Deck 3 l h) :
    track D (probe p G) 0 = residue p D := by
  have hz : D.level (routeProduct p.b) 0 = 1 := by
    funext i
    rw [Deck.level,Deck.col_apply,route_zero,map_one];rfl
  rw [w.probe_level D (p.raw_pos.trans p.raw_lt),hz,mul_one,
    noise_zero _ _ _ (by simpa using p.raw_lt),add_zero]

theorem probe_early (D : Deck 3 l h) (hi : i < reach p) :
    track D (probe p G) i ∈ affineLine (residue p D) := by
  have hn := hi.trans_le (reach_le p)
  have hd := p.raw_lt
  obtain ⟨c,hc⟩ := route_constant w.trail D hn
  rw [w.probe_level D (by omega),hc,noise_zero _ _ _ (by unfold reach at hi;omega),
    mul_smul_comm,mul_one,add_zero]
  exact Submodule.smul_mem _ _ (index_line _)


theorem noise_held (ht : Supplies p D T)
    (hc : Contains W (residue p D) (track D (signal p)) (track D T) (reach p))
    (hi : i ≤ p.raw) : noise p G D i ∈ W := by
  have hd := p.raw_lt
  by_cases he : p.raw + i < p.d
  · rw [noise_zero _ _ _ he];exact W.zero_mem
  have hs := segment_space w.trail hc.one hc.head (by unfold reach;omega)
  exact (ht.2 W hc.one hc.extra hs).fixed G (p.raw+i) (by omega)

theorem probe_control (ht : Supplies p D T)
    (hc : Contains W (residue p D) (track D (signal p)) (track D T) (reach p)) :
    (∀ i < p.raw, track D (probe p G) i ∈ W) ∧
      track D (probe p G) p.raw - residue p D ^ 2 ∈ W := by
  constructor
  · intro i hi
    obtain ⟨c,he⟩ := route_constant w.trail D hi
    rw [w.probe_level D (hi.trans p.raw_lt),he,mul_smul_comm,mul_one]
    exact W.add_mem (W.smul_mem c hc.first) (w.noise_held ht hc hi.le)
  obtain ⟨c,he⟩ := route_residue w.trail D
  rw [w.probe_level D p.raw_lt,he,mul_add,mul_smul_comm,mul_one,sq,
    add_assoc,add_sub_cancel_left]
  exact W.add_mem (W.smul_mem c hc.first) (w.noise_held ht hc le_rfl)

end Quiet
end StanleyM3.Three

