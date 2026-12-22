module
public import StanleyM3.HFT.Slopes
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

variable {s t' : Multiset RTree}
variable [IsAlgClosed E]

theorem no_lines (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y : RTree, y.order = r → π y.U ≠ 0) (hx : x ∈ s) (ha : Active r j x)
    (H : IntermediateField (lower π (j-1)) E) (hu : Transcendental H (π (p j)))
    (l m : H) (hv : ∀ y ∈ s+t', y.order = r →
      π (translated r j y) = l.val * π (p j) + m.val) : False := by
  have hf : ∀ y, ∃ a b : H[X], y ∈ s+t' →
      atU (π (p j)) a b = y.D.map π ∧ Slope π r j y (b.map (algebraMap H E)) := by
    intro y
    by_cases he : y ∈ s+t'
    · obtain ⟨a,b,h1,h2⟩ := line_exists (x := y) H d.lt hb l m (by
        rcases d.split y he with ⟨h1,h2⟩|h
        · exact Or.inl ⟨h1,h2,hv _ he h1⟩
        · exact Or.inr h)
      exact ⟨a,b,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨0,0,fun h => (he h).elim⟩
  choose a b h using hf
  have eq (u : Multiset RTree) (hs : ∀ y ∈ u, y ∈ s+t') :
      (u.map (fun y => atU (π (p j)) (a y) (b y))).prod = (u.map D).prod.map π := by
    rw [Polynomial.map_multiset_prod,Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun y hy => (h y (hs y hy)).1
  have hx' : x ∈ s+t' := Multiset.mem_add.mpr (.inl hx)
  have hxs := (h _ hx').2
  obtain ⟨y,hy,ey⟩ := linear_match hu a b x hx (slope_active d.lt ha hxs).1 (t := t') (by
    rw [eq s (fun _ hz => Multiset.mem_add.mpr (.inl hz)),
      eq t' (fun _ hz => Multiset.mem_add.mpr (.inr hz)),d.eq])
  have hy' : y ∈ s+t' := Multiset.mem_add.mpr (.inr hy)
  rw [(h _ hx').1,(h _ hy').1] at ey
  exact collision (x := x) (y := y) d.ind d.lt hb (fun e => Multiset.disjoint_left.mp d.disj hx (e.symm ▸ hy))
    ha hxs (h _ hy').2 (fun h => short_of_max d.toSizes hx' h le_rfl)
    (fun h => short_of_max d.toSizes hy' h le_rfl) (hn x) (hn y)
    (fun ex ey => common d y hy' ey x hx' ex) ey

def NonAffine (π : R →+* E) (r j : ℕ) (x : RTree) : Prop :=
  ∀ l m : E, IsAlgebraic (lower π (j-1)) l → IsAlgebraic (lower π (j-1)) m →
    π (translated r j x) ≠ l * π (p j) + m

theorem forbid (d : Data π r j s t') (hb : r < 2*j)
    (hn : ∀ y : RTree, y.order = r → π y.U ≠ 0) (ha : Attained r j s t')
    (hx : x ∈ s+t') (ho : x.order = r) : NonAffine π r j x := by
  intro l m hl hm he
  let H := algebraicClosure (lower π (j-1)) E
  let L : H := ⟨l,mem_algebraicClosure_iff.mpr hl⟩
  let M : H := ⟨m,mem_algebraicClosure_iff.mpr hm⟩
  have hu := (independent_variable d.ind d.pos d.lt).extendScalars H
  have hv : ∀ y ∈ s+t', y.order = r →
      π (translated r j y) = L.val * π (p j) + M.val := by
    intro y hy hy'
    rw [translated_same ho hy' (common d x hx ho y hy hy')]
    exact he
  obtain ⟨z,hz,hza⟩ := ha
  rcases Multiset.mem_add.mp hz with hz|hz
  · exact no_lines d hb hn hz hza H hu L M hv
  · exact no_lines (data_swap d) hb hn hz hza H hu L M (by rw [add_comm]; exact hv)

theorem child_required (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (ha : NonAffine π r j x) :
    ∃ z ∈ x.children, z.order = j := by
  by_contra! hm
  have he := missing d hb hx ho hm
  have hθ : IsAlgebraic (lower π (j-1)) (π (layer x.P (r-j))) := by
    rw [← core_coeff ho d.lt.le]
    have e := isAlgebraic_algebraMap (A := E)
      (coord π (j-1) (x.L.coeff j))
    rwa [coord_apply,silence (short_of_max d.toSizes hx ho le_rfl) (by omega) j le_rfl] at e
  apply ha _ _ hθ.neg he
  ring

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused

/-- The index j is attained by a smaller tree or a child of a maximal
one. This hypothesis matters when all maximal slopes vanish. -/
theorem noaffine {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (ha : Attained r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    ∀ x ∈ s+t, x.order = r → NonAffine π r j x ∧ ∃ z ∈ x.children, z.order = j := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  have d := from_bags hf b hs φ φ.injective
  intro _ _ _ x hx ho
  have hn := forbid d hb (fun y hy =>
    (map_ne_zero_iff φ φ.injective).mpr (b.nonzero y hy)) ha hx ho
  exact ⟨hn,child_required d hb hx ho hn⟩

end StanleyM3.HFT
