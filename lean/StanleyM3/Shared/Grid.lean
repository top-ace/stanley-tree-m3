module
public import StanleyM3.Shared.Residues
public import Mathlib.Algebra.Polynomial.Bivariate
@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Polynomial.Bivariate
variable {S T : Type} [CommRing S] [CommRing T]

theorem swap_entry (F : S[X][X]) (i b : ℕ) :
    ((swap F).coeff i).coeff b = (F.coeff b).coeff i := by
  induction F using Polynomial.induction_on' with
  | add F G h h' => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,h,h']
  | monomial n f =>
    rw [swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,← C_mul_X_pow_eq_monomial,
      coeff_C_mul_X_pow]
    split <;> simp

/-- Move the innermost (weight) variable to the outside. -/
def cycle : S[X][X][X] →+* S[X][X][X] :=
  swap.toAlgHom.toRingHom.comp (mapRingHom swap.toAlgHom.toRingHom)

theorem cycle_eq (P : S[X][X][X]) : cycle P =
    swap (P.map swap.toAlgHom.toRingHom) := rfl

theorem cycle_entry (P : S[X][X][X]) (i j r : ℕ) :
    (((cycle P).coeff i).coeff j).coeff r = (((P.coeff j).coeff r).coeff i) := by
  rw [cycle_eq,swap_entry,coeff_map]
  exact swap_entry _ _ _

theorem cycle_atom (a : S[X]) (b : S) :
    cycle (C (C a + X) + X*C (C (C b))) =
    a.map (C.comp C) + C (C X + X*C (C b)) := by
  rw [cycle_eq,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,
    Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe,AlgEquiv.coe_toAlgHom,AlgHom.coe_toRingHom,
    map_add,map_mul,swap_Y,swap_C,Polynomial.map_map,Polynomial.map_C]
  ring

def board (A : RTree → S) (f : RTree → S) (l : Multiset RTree) : S[X][X] :=
  lin (fun x => C (A x)+X) (fun x => C (f x)) l

def sheet (A : RTree → S[X]) (f : RTree → S) (l : Multiset RTree) : S[X][X][X] :=
  (l.map fun x => (A x).map (C.comp C) + C (C X + X*C (C (f x)))).prod

theorem sheet_eq (A : RTree → S[X]) (f : RTree → S) (l : Multiset RTree) :
    sheet A f l = cycle (board A (C ∘ f) l) := by
  rw [sheet,board,lin,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => (cycle_atom (A x) (f x)).symm)

theorem board_map (A f : RTree → S) (l : Multiset RTree) (σ : S →+* T) :
    (board A f l).map (mapRingHom σ) = board (σ ∘ A) (σ ∘ f) l := by
  rw [board,lin_map]
  have e : mapRingHom σ ∘ (fun x => C (A x)+X) = (fun x => C ((σ ∘ A) x)+X) := by
    funext x
    change (C (A x)+X).map σ = _
    rw [Polynomial.map_add,Polynomial.map_C,Polynomial.map_X];rfl
  rw [e,show mapRingHom σ ∘ (fun x => C (f x)) = (fun x => C ((σ ∘ f) x))
      from funext (fun _ => Polynomial.map_C σ)]
  rfl

def grid (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) :=
  sheet (atom φ) (φ ∘ f) l - sheet (atom φ) (φ ∘ f) h

theorem grid_entry (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) (i j r : ℕ) :
    (((grid φ f l h).coeff i).coeff j).coeff r =
    ((((board (atom φ) (C ∘ φ ∘ f) l - board (atom φ) (C ∘ φ ∘ f) h).coeff j).coeff r).coeff i) := by
  rw [grid,sheet_eq,sheet_eq,← map_sub cycle,cycle_entry]

theorem grid_map (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) (σ : S →+* T) (i j r : ℕ) :
    σ ((((grid φ f l h).coeff i).coeff j).coeff r) =
    (((grid (σ.comp φ) f l h).coeff i).coeff j).coeff r := by
  rw [grid_entry,grid_entry]
  have e : mapRingHom σ ∘ atom φ = atom (σ.comp φ) := funext (natural_atom φ σ)
  have he : mapRingHom σ ∘ C ∘ φ ∘ f = C ∘ (σ.comp φ) ∘ f := funext (fun x => Polynomial.map_C _)
  have t (F : S[X][X][X]) : σ (((F.coeff j).coeff r).coeff i) =
      ((((F.map (mapRingHom (mapRingHom σ))).coeff j).coeff r).coeff i) := by
    simp only [coeff_map,show ∀ s : S[X], mapRingHom σ s = s.map σ from fun _ => rfl,
      show ∀ s : S[X][X], mapRingHom (mapRingHom σ) s = s.map (mapRingHom σ) from fun _ => rfl]
  rw [t,Polynomial.map_sub,board_map,board_map,e,he]

theorem grid_zero (φ : Z →+* S) {f : RTree → Z}
    (he : (((grid embed f l h).coeff i).coeff j).coeff r = 0) :
    (((grid φ f l h).coeff i).coeff j).coeff r = 0 := by
  have h₁ := grid_map (RingHom.id Z) f l h embed i j r
  have h₂ := grid_map (RingHom.id Z) f l h φ i j r
  rw [RingHom.comp_id] at h₁ h₂
  rw [← h₂,injective ((h₁.trans he).trans (map_zero _).symm),map_zero]

end StanleyM3.Shared
