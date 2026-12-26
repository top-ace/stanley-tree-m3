module
public import StanleyM3.Shared.ProductTerm

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem lin_at_base (A : RTree → K[X]) (x : RTree) (l : Multiset RTree) :
    (lin (fun y => A y-1) (fun _ => 1) l).eval (1-A x) =
      (l.map fun y => A y-A x).prod := by
  rw [lin_eval]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun y _ => ?_)
  ring

theorem bundle_test (A : RTree → K[X]) (hx : x ∈ l)
    (hd : X^n ∣ bundle A l - bundle A h) :
    X^n ∣ (h.map fun y => A y-A x).prod := by
  rw [bundle_lin,bundle_lin] at hd
  have he : X^n ∣ ((lin (fun y => A y-1) (fun _ => 1) l -
      lin (fun y => A y-1) (fun _ => 1) h).eval (1-A x)) := by
    apply dvd_eval
    intro j
    apply X_pow_dvd_iff.mpr
    intro i hi
    have e := congrArg (fun P : K[X] => P.coeff j) (X_pow_dvd_iff.mp hd i hi)
    simp only [coeff_sub,swap_entry,coeff_zero] at e
    rwa [coeff_sub,coeff_sub]
  rw [eval_sub,lin_at_base,lin_at_base,Multiset.prod_eq_zero
    (Multiset.mem_map.mpr ⟨x,hx,sub_self _⟩),zero_sub] at he
  exact dvd_neg.mp he

namespace Data
variable (g : Data a m s k l h u) (φ : Z →+* K)

def colors := nodes (φ ∘ g.beta) l
def partL := group (φ ∘ g.beta) l
def partR := group (φ ∘ g.beta) h
def count (b : K) := (g.partL φ b).card
def change (b : K) := bundle (atom φ) (g.partL φ b) - bundle (atom φ) (g.partR φ b)
def row (n : ℕ) (b : K) := (g.change φ b).coeff n

theorem map_eq : l.map (φ ∘ g.beta) = h.map (φ ∘ g.beta) := by
  rw [← Multiset.map_map,g.matched,Multiset.map_map]

theorem color_left (hx : x ∈ l) : φ (g.beta x) ∈ g.colors φ := nodes_mem.mpr ⟨_,hx,rfl⟩

theorem color_right (hx : x ∈ h) : φ (g.beta x) ∈ g.colors φ := by
  unfold colors nodes
  rw [g.map_eq]
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx)

theorem size_eq (b : K) : (g.partL φ b).card = (g.partR φ b).card := by
  rw [partL,partR,group_card,group_card,g.map_eq]

theorem count_total : ∑ b ∈ g.colors φ, g.count φ b = m :=
  (size_sum _ _).trans g.lenL

theorem count_pos {b : K} (hb : b ∈ g.colors φ) : 0 < g.count φ b := group_pos hb

theorem row_small (b : K) (hi : g.count φ b ≤ i) : (g.row φ n b).coeff i = 0 :=
  bundle_small _ (g.size_eq φ b) n hi

end Data

structure First (g : Data a m s k l h u) (φ : Z →+* K) (n : ℕ) : Prop where
  low : ∀ b ∈ g.colors φ, X^n ∣ g.change φ b
  nonzero : ∃ b ∈ g.colors φ, g.row φ n b ≠ 0

theorem Collision.first (p : Collision g φ z) : ∃ n, First g φ n := by
  have hh : ∃ n, ∃ b ∈ g.colors φ, g.row φ n b ≠ 0 := by
    by_contra! hv
    let b := φ (g.beta g.base)
    have hb := g.color_left φ g.mem
    have hz : g.change φ b = 0 := by
      ext i : 2
      rw [coeff_zero];exact hv i b hb
    have hl : g.base ∈ g.partL φ b := group_mem.mpr ⟨g.mem,rfl⟩
    have he (n : ℕ) : X^n ∣ ((g.partR φ b).map fun y => atom φ y - atom φ g.base).prod :=
      bundle_test _ hl (by change _ ∣ g.change φ b;rw [hz];exact dvd_zero _)
    have h₀ : ((g.partR φ b).map fun y => atom φ y - atom φ g.base).prod = 0 := by
      ext i : 2
      rw [coeff_zero];exact X_pow_dvd_iff.mp (he (i+1)) i (by omega)
    obtain ⟨y,hy,hy'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h₀)
    exact p.separate g g.mem (group_mem.mp hy).1 (by rw [← sub_eq_zero.mp hy',sub_self];exact dvd_zero _)
  refine ⟨Nat.find hh,fun b hb => X_pow_dvd_iff.mpr (fun i hi => ?_),Nat.find_spec hh⟩
  by_contra hn
  exact Nat.find_min hh hi ⟨b,hb,hn⟩

end StanleyM3.Shared
