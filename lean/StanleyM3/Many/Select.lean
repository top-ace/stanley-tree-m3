module
public import StanleyM3.Many.Mismatch

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}

def faithful (τ : ℕ → ℚ) (F : R) :=
  F≠0 → MvPolynomial.eval τ (layer F (first F)) ≠ 0

theorem choose_good (S : Finset R) : ∃ τ, ∀ F ∈ S, faithful τ F := by
  let U := S.erase 0
  let B := ∏ F ∈ U,layer F (first F)
  have hb : B ≠ 0 := prod_ne_zero_iff.mpr (fun F hF => (starts (mem_erase.mp hF).1).2)
  obtain ⟨τ,hτ⟩ := Classical.byContradiction
    (fun h : ¬∃ τ, MvPolynomial.eval τ B ≠ 0 => hb (MvPolynomial.funext fun τ => by
      rw [map_zero]; exact Classical.byContradiction fun he => h ⟨τ,he⟩))
  unfold B at hτ
  rw [map_prod,prod_ne_zero_iff] at hτ
  exact ⟨τ,fun F hF hn => hτ F (mem_erase.mpr ⟨hn,hF⟩)⟩

theorem faithful.order {F G : R} (ht : faithful τ (F-G)) (hs : Starts n (F-G)) :
    X^n ∣ readAt τ F-readAt τ G ∧ (readAt τ F-readAt τ G).coeff n ≠ 0 := by
  rw [← map_sub]
  refine ⟨(readAt_low τ hs.1).dvd,?_⟩
  rw [readAt_coeff,← hs.first_eq];exact ht hs.ne

theorem faithful.kept {F : R} (ht : faithful τ F) (h : F≠0) : readAt τ F≠0 := by
  intro he
  exact ht h (by rw [← readAt_coeff,he,coeff_zero])

def costAt (x : Fin m → RTree) (k H e : ℕ) (i j : Fin m) := heights k x i j-(H-e)

def pointAt (τ : ℕ → ℚ) (x : Fin m → RTree) (J : ℕ) (i : Fin m) :=
  readAt τ (product (x i) J)

def newAt (τ : ℕ → ℚ) (x y : Fin m → RTree) (J δ : ℕ) (i : Fin m) :=
  readAt τ ((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)

def ChartSheet (a d δ e J H k : ℕ) (x y : Fin m → RTree) (τ : ℕ → ℚ) :=
  Sheet d δ e (Arow τ x) (Arow τ y) (Erow τ (a-J) x)
    (Erow τ (a-J-δ) x) (Erow τ (a-J-δ) y)
    (pointAt τ x J) (newAt τ x y J δ) (costAt x k H e)


variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem select_sheet (hm : 4 ≤ m) : ∃ τ, ChartSheet a d δ e J H k x y τ := by
  let slopes (p : Fin m × Fin m) := M3.slope (a-J) (x p.1)-M3.slope (a-J) (x p.2)
  let leaves (p : Fin m × Fin m) := product (x p.1) J-product (x p.2) J
  let gaps (i) := (underneath J δ (x i)).Q-(underneath J δ (y i)).Q
  obtain ⟨τ,hτ⟩ := choose_good (univ.image slopes ∪ univ.image leaves ∪ univ.image gaps)
  have hd := q.width.trans q.endpoint
  refine ⟨τ,hm,q.distance,q.short,q.height,?_,fun i j hj => q.drop_bounds hj,
    raw_contact q,?_,?_,?_,?_,?_,common_next q τ,arrival q τ,tip_order q τ,?_,
    (chart q hm).strip τ (by have := q.beyond;omega)⟩
  · intro i j
    rw [costAt,costAt,Cross.heights_symm k x i j]
  · intro i j h
    exact (hτ (slopes (i,j)) (mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ (mem_univ _))))).order (q.slope_contact h)
  · intro i j h
    exact (hτ (leaves (i,j)) (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ _))))).order (q.trunk_start h)
  · intro i
    exact (common_trunk (x:=x) (J:=J) τ i).trans_ne one_ne_zero
  · intro i j
    exact ((raw_low q τ i j).down q.width).dvd
  · intro i
    exact ((diag_low q τ i).down ((Nat.add_le_add_right hd _).trans (q.limit i))).dvd
  obtain ⟨i,hi⟩ := q.wrong
  exact ⟨i,(hτ (gaps i) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))).kept
    (sub_ne_zero.mpr (Q_injective.ne hi))⟩

end StanleyM3.Many
