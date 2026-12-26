module
public import StanleyM3.Three.RawTests

/-! Coefficients of normalized series as vectors on six signed slots.
Moment equations are finite bilinear convolutions. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

abbrev V := Vec Fr 3
abbrev Seq := ℕ → V
abbrev Space := Submodule Fr V
variable {U T Z : Seq} {α β γ : V} {f g : RTree → R[X]}

def track (D : Deck 3 l h) (f : RTree → R[X]) : Seq :=
  fun i => D.col (fun z => (f z).coeff i)

theorem track_level (D : Deck 3 l h) (f : RTree → R) (i j : ℕ) :
    track D (columnAt i f) j = D.level f (i+j) := by
  apply D.col_congr
  intro z _
  rw [columnAt,tail_coeff]

theorem track_product (D : Deck 3 l h) (f g : RTree → R[X]) (i : ℕ) :
    track D (fun z => f z*g z) i =
      ∑ p ∈ antidiagonal i, track D f p.1 * track D g p.2 := by
  funext r
  simp only [track,Deck.col_apply,coeff_mul,map_sum,map_mul,Finset.sum_apply,Pi.mul_apply]

def Paired (k : ℕ) (U T : Seq) :=
  ∀ i < k, (∑ p ∈ antidiagonal i, form Fr 3 (U p.1) (T p.2)) = 0

def Balanced (k : ℕ) (U : Seq) :=
  ∀ i < k, contrast Fr 3 (U i) = 0

theorem balance (D : Deck 3 l h) (hd : X^k ∣ bracket l h f) : Balanced k (track D f) := by
  intro i hi
  rw [track,D.contrast_col,← bracket_coeff,X_pow_dvd_iff.mp hd _ hi,map_zero]

theorem pairing (D : Deck 3 l h) (hd : X^k ∣ bracket l h (fun z => f z*g z)) :
    Paired k (track D f) (track D g) := by
  intro i hi
  have hh := balance D hd i hi
  rw [track_product,map_sum] at hh
  exact hh

theorem paired_at (hp : Paired k U T) (hk : 0 < k) : form Fr 3 (U 0) (T 0) = 0 := by
  simpa using hp 0 hk

def perpendicular (α : V) := (form Fr 3).orthogonal (affineLine α)

theorem mem_perpendicular : β ∈ perpendicular α ↔
    contrast Fr 3 β = 0 ∧ form Fr 3 α β = 0 := by
  rw [perpendicular,LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h => ⟨?_,h α (index_line _)⟩,?_⟩
  · simpa only [form_apply,one_mul] using h _ (base_line _)
  rintro ⟨hc,hf⟩ v hv
  obtain ⟨a,b,rfl⟩ := line_mem.mp hv
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    hf,form_apply,one_mul,hc,smul_zero,smul_zero,zero_add]

theorem perp_pair (hu : β ∈ affineLine α) (hv : γ ∈ perpendicular α) :
    form Fr 3 β γ = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hv _ hu

theorem perp_base (ha : contrast Fr 3 α = 0) : (1:V) ∈ perpendicular α := by
  rw [mem_perpendicular,form_apply,mul_one,ha]
  exact ⟨contrast_one _ _,rfl⟩

theorem first_perp (hz : Balanced k U) (hp : Paired k Z U)
    (hZ : ∀ i < n, Z i ∈ affineLine (Z 0)) (hn : n ≤ k) (hi : i < n) :
    U i ∈ perpendicular (Z 0) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    refine mem_perpendicular.mpr ⟨hz _ (by omega),?_⟩
    have he := hp i (by omega)
    rw [sum_eq_single_of_mem (0,i) (by simp)] at he
    · exact he
    rintro ⟨p,q⟩ h hne
    simp only [mem_antidiagonal,ne_eq,Prod.mk.injEq] at h hne
    exact perp_pair (hZ p (by omega)) (ih q (by omega) (by omega))

end StanleyM3.Three

