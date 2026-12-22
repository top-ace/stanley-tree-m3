module
public import StanleyM3.HFT.Collisions
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open Polynomial
variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- A factor linear in the transcendental variable U. -/
def line (a b : K[X]) : K[X][X] := a.map C + C X * b.map C

def plug (u : E) : K[X] →+* E := (aeval u).toRingHom
def atU (u : E) (a b : K[X]) := a.map (algebraMap K E) + C u * b.map (algebraMap K E)

theorem line_at (u : E) (a b : K[X]) : (line a b).map (plug u) = atU u a b := by
  have e : (plug u).comp C = algebraMap K E := RingHom.ext (aeval_C u)
  rw [line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,
    Polynomial.map_map,e,show plug u X = u from aeval_X u]
  rfl

abbrev Func (E : Type) [Field E] := FractionRing E[X]
abbrev ι (E : Type) [Field E] := algebraMap E[X] (Func E)

def atRoot (w : Func E) : K[X][X] →+* Func E :=
  eval₂RingHom (eval₂RingHom (((ι E).comp C).comp (algebraMap K E)) w) (ι E X)

theorem root_map (w : Func E) (a : K[X]) :
    atRoot w (a.map C) = ι E (a.map (algebraMap K E)) := by
  let f := ((ι E).comp C).comp (algebraMap K E)
  have e : (eval₂RingHom f w).comp C = f := RingHom.ext (fun _ => eval₂_C _ _)
  change eval₂ (eval₂RingHom f w) (ι E X) (a.map C) = _
  rw [eval₂_map,e]
  have h := hom_eval₂ (a.map (algebraMap K E)) C (ι E) X
  rw [eval₂_C_X,eval₂_map] at h
  exact h.symm

theorem root_line (w : Func E) (a b : K[X]) :
    atRoot w (line a b) = ι E (a.map (algebraMap K E)) + w*ι E (b.map (algebraMap K E)) := by
  have e : atRoot (K := K) w (C X) = w := by
    simp only [atRoot,coe_eval₂RingHom,eval₂_C,eval₂_X]
  rw [line,map_add,map_mul,e,root_map,root_map]

/-- Compare a chosen root in U over E(T). Only the chosen slope needs
to be nonzero. -/
theorem linear_match {α : Type} {s t : Multiset α} {u : E}
    (hu : Transcendental K u) (a b : α → K[X]) (x : α) (hx : x ∈ s)
    (hn : (b x).map (algebraMap K E) ≠ 0)
    (he : (s.map (fun i => atU u (a i) (b i))).prod =
      (t.map (fun i => atU u (a i) (b i))).prod) :
    ∃ y ∈ t, atU u (a x) (b x) * (b y).map (algebraMap K E) =
      atU u (a y) (b y) * (b x).map (algebraMap K E) := by
  let F := fun i => line (a i) (b i)
  have eq : (s.map F).prod = (t.map F).prod := by
    apply Polynomial.map_injective (plug u) (transcendental_iff_injective.mp hu)
    simp only [Polynomial.map_multiset_prod,Multiset.map_map,Function.comp_def,F,line_at]
    exact he
  let f := algebraMap K E
  let w := -(ι E ((a x).map f)) / ι E ((b x).map f)
  have hι := IsFractionRing.injective E[X] (Func E)
  have hw : ι E ((b x).map f) ≠ 0 := (map_ne_zero_iff _ hι).mpr hn
  have hz : atRoot w (F x) = 0 := by
    unfold F w
    rw [root_line,div_mul_cancel₀ _ hw,
      add_neg_cancel]
  have ht : atRoot w (t.map F).prod = 0 := by
    rw [← eq]
    obtain ⟨s',hs⟩ := Multiset.exists_cons_of_mem hx
    rw [hs,Multiset.map_cons,Multiset.prod_cons,map_mul,hz,zero_mul]
  rw [_root_.map_multiset_prod,Multiset.map_map,Multiset.prod_eq_zero_iff] at ht
  obtain ⟨y,hy,h⟩ := Multiset.mem_map.mp ht
  change atRoot w (line (a y) (b y)) = 0 at h
  rw [root_line] at h
  have he' : (a x).map f * (b y).map f = (a y).map f * (b x).map f := by
    apply hι
    rw [map_mul,map_mul]
    change ι E ((a y).map f) + w*ι E ((b y).map f) = 0 at h
    unfold w at h
    field_simp at h
    linear_combination -h
  refine ⟨y,hy,?_⟩
  unfold atU
  dsimp [f] at he'
  linear_combination he'

end StanleyM3.HFT.High
