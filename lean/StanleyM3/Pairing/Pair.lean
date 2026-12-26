module
public import StanleyM3.Pairing.PairMissing

/-! The common-type case of the first failure admits a unique matching
by labels. Every row has one exceptional order, determined by its sum. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


namespace Gamma
variable (g : Gamma a m s k l h u)
include g

theorem nodup (ht : Table (l+h) a) : (l.map (label k)).Nodup :=
  g.toPair.repeated g.positive g.short g.failure.prefix g.common_slope g.varying (g.matched ht)

theorem diagonal_gt (hx : x ∈ l) (hy : y ∈ h) (he : label k x = label k y) :
    k < rho x y := by
  have h₀ : Agree (k+1) y.P x.P := by
    intro i hi
    by_cases e : i = k
    · subst i;exact he.symm
    exact g.failure.prefix i (by omega) y (Multiset.mem_add.mpr (.inr hy))
      x (Multiset.mem_add.mpr (.inl hx))
  exact (agree_sub.mpr h₀).le_first (sub_ne_zero.mpr (fun e =>
    g.separate hx hy (P_injective e.symm)))

theorem diagonal (ht : Table (l+h) a) (hx : x ∈ l) (hy : y ∈ h) (he : label k x = label k y) :
    rho x y = gap l h u u - (m-1)*k := by
  have hn := g.nodup ht
  rw [g.matched ht] at hn
  have hcard := g.lenR
  have hs := g.row_sum hx
  obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem hy
  rw [hv,Multiset.map_cons,Multiset.nodup_cons] at hn
  rw [hv,Multiset.card_cons] at hcard
  have hm : v.map (rho x) = v.map (fun _ => k) := by
    apply Multiset.map_congr rfl
    intro z hz
    apply g.labels_ne hx (by rw [hv]; exact Multiset.mem_cons_of_mem hz)
    intro en
    exact hn.1 (Multiset.mem_map.mpr ⟨z,hz,en.symm.trans he⟩)
  rw [hv,Multiset.map_cons,Multiset.sum_cons,hm,Multiset.map_const',Multiset.sum_replicate,
    smul_eq_mul,show v.card = m-1 by omega,← hv] at hs
  omega

theorem gap_large (ht : Table (l+h) a) : k < gap l h u u - (m-1)*k := by
  obtain ⟨x,hx⟩ := g.exists_left
  have he : label k x ∈ h.map (label k) := by
    rw [← g.matched ht]
    exact Multiset.mem_map_of_mem _ hx
  obtain ⟨y,hy,hxy⟩ := Multiset.mem_map.mp he
  rw [← g.diagonal ht hx hy hxy.symm]
  exact g.diagonal_gt hx hy hxy.symm

end Gamma

/-- Pairing at the first failure with a common upper type. The two
multisets are matched by a label occurring exactly once on each side. -/
theorem pair (p : Pair a m s l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hc : Common (l+h) (fun x => code x k)) :
    u = v ∧ l.map (label k) = h.map (label k) ∧ (l.map (label k)).Nodup ∧
    k < gap l h u v - (m-1)*k ∧
    ∀ x ∈ l, ∀ y ∈ h,
      (label k x ≠ label k y → rho x y = k) ∧
      (label k x = label k y → rho x y = gap l h u v - (m-1)*k) := by
  have hu := smaller_eq p hf hc
  subst v
  have g : Gamma a m s k l h u := ⟨p,hf,hc⟩
  exact ⟨rfl,g.matched ht,g.nodup ht,g.gap_large ht,
    fun _ hx _ hy => ⟨g.labels_ne hx hy,g.diagonal ht hx hy⟩⟩

end StanleyM3.Pairing

