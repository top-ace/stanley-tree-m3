module
public import StanleyM3.Pairing.PowerPlane

/-! Transfer a linear constraint from the first layers of a new upper
tree to every layer of its polynomial. The common path contributes a
unit, and rebuilding adds only products by fixed polynomials, sums and
completions. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t : ℕ} {f g : RTree → R}

namespace Deck
variable (D : Deck m l h) {W : Submodule Fr (Vec Fr m)}

def InSpace (W : Submodule Fr (Vec Fr m)) (f : RTree → R) :=
  ∀ n, D.level f n ∈ W

theorem cancel_fixed (ha : layer A 0 = 1)
    (hh : ∀ i < n, D.level (fun z => A*f z) i ∈ W) (hi : i < n) : D.level f i ∈ W := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he := hh i hi
    rw [D.level_scalar,← add_sum_erase _ _ (show (0,i) ∈ antidiagonal i by simp),ha,
      map_one,one_smul] at he
    apply (W.add_mem_iff_left _).mp he
    apply Submodule.sum_mem
    rintro ⟨a,b⟩ hb
    simp only [mem_erase,mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb
    exact W.smul_mem _ (ih b (by omega) (by omega))

variable {D}

theorem InSpace.fixed (hf : D.InSpace W f) (A : R) :
    D.InSpace W (fun z => A*f z) := by
  intro i
  rw [D.level_scalar]
  exact Submodule.sum_mem _ fun _ _ => W.smul_mem _ (hf _)

theorem InSpace.add (hf : D.InSpace W f) (hg : D.InSpace W g) :
    D.InSpace W (fun z => f z+g z) := by
  intro i
  rw [D.level_add]
  exact W.add_mem (hf i) (hg i)

theorem InSpace.complete (hf : D.InSpace W f) (j : ℕ) :
    D.InSpace W (fun z => StanleyM3.complete j (f z)) := by
  intro i
  rw [D.level_C]
  split
  · exact Submodule.sum_mem _ fun _ _ => W.smul_mem _ (hf _)
  exact W.zero_mem

theorem InSpace.congr (hf : D.InSpace W f) (he : ∀ z ∈ l+h, f z = g z) :
    D.InSpace W g := by
  intro i
  unfold level
  rw [← D.col_congr (f := fun z => layer (f z) i) (g := fun z => layer (g z) i)
    (fun z hz => by rw [he z hz])]
  exact hf _

theorem InSpace.attach {Y : RTree → RTree} (hf : D.InSpace W (fun z => (Y z).P))
    (hy : ∀ z ∈ l+h, (Y z).order = n) : D.InSpace W (fun z => (Y z).Q) := by
  apply (hf.add (hf.complete n)).congr
  intro z hz
  rw [Q_eq,U,hy z hz]

theorem InSpace.path {Y : RTree → RTree} (hf : D.InSpace W (fun z => (Y z).P))
    (hy : ∀ z ∈ l+h, (Y z).order = n) (p : List RTree) :
    D.InSpace W (fun z => (plug p (Y z)).P) := by
  induction p with
  | nil => exact hf
  | cons x p ih =>
    have ho : ∀ z ∈ l+h, (plug p (Y z)).order = StanleyM3.Path.span p+n := by
      intro z hz
      rw [order_plug,hy z hz]
    apply ((ih.attach ho).fixed x.P).congr
    intro z _
    rw [plug,P_link]

end Deck

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem uniform :
    ∃ (p : List RTree) (Y : RTree → RTree), ∀ z ∈ l+h,
      (Y z).order = j-b ∧ upper z j = plug p (Y z) := by
  classical
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have he (z : RTree) : ∃ y : RTree, z ∈ l+h →
      y.order = j-b ∧ upper z j = plug (route x b) y := by
    by_cases hz : z ∈ l+h
    · have h := w.last z hz
      have hb := h.2.2.1
      have hh := w.half
      have ho := w.maximal z hz
      obtain ⟨y,_,hy,hp,_⟩ := correctpath h (by omega)
      rw [(w.same hz hx').route_eq (show b ≤ j-1 by omega) (by omega)] at hp
      exact ⟨y,fun _ => ⟨hy,hp⟩⟩
    exact ⟨x,fun h => (hz h).elim⟩
  choose Y hY using he
  exact ⟨route x b,Y,hY⟩

theorem transfer (D : Deck m l h) {W : Submodule Fr (Vec Fr m)}
    (hp : ∀ i < j-b, D.col (upperLayer j i) ∈ W) :
    D.InSpace W (fun z => (upper z j).Q) := by
  obtain ⟨p,Y,hY⟩ := w.uniform
  have hy (z) (hz : z ∈ l+h) := (hY z hz).1
  have ht : D.InSpace W (fun z => (Y z).P) := by
    intro i
    by_cases hi : i < j-b
    · apply D.cancel_fixed (n := j-b) (off_zero p) _ hi
      intro n hn
      have he : D.level (fun z => off p*(Y z).P) n = D.col (upperLayer j n) := by
        apply D.col_congr
        intro z hz
        rw [upperLayer,(hY z hz).2]
        exact (truncate_path p (Y z) n (hn.trans_eq (hy z hz).symm)).symm
      rw [he]
      exact hp n hn
    have he : D.level (fun z => (Y z).P) i = 0 := by
      funext q
      rw [Deck.level,Deck.col_apply,layer,coeff_eq_zero_of_natDegree_lt
        ((Y (D.tree q)).P_degree.trans_le ((hy _ (D.mem q)).trans_le (not_lt.mp hi))),map_zero]
      rfl
    rw [he]; exact W.zero_mem
  have ho (z) (hz : z ∈ l+h) : (upper z j).order = j := (w.present hz).upper_order w.jpos
  apply Deck.InSpace.attach _ ho
  apply (ht.path hy p).congr
  intro z hz
  rw [(hY z hz).2]

end Defect
end StanleyM3.Pairing

