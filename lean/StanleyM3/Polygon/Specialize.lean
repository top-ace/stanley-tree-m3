module
public import StanleyM3.Polygon.Chart
public import StanleyM3.Polygon.Completion
public import StanleyM3.Moments.Specialization

/-! Finite specialization tests over a rational function field with an
arbitrary set of indeterminates. Only values at the chosen points
are used, with no total evaluation map on the field. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
open Moments
variable {σ K : Type} [Field K] [Algebra (MvPolynomial σ ℚ) K]
variable {x : σ → ℚ} {u v : K × K} {a b : V}
variable {m : ℕ} {s : Shape} {π : Fin s.size ≃ Fin m}
variable {P T : Fin m → K × K} {A U : Fin m → V} {S : Finset (K × K)}

def AtPoint (x : σ → ℚ) (u : K × K) (a : V) : Prop :=
  Specializes x u.1 a.1 ∧ Specializes x u.2 a.2

theorem AtPoint.add (h : AtPoint x u a) (h' : AtPoint x v b) :
    AtPoint x (u+v) (a+b) := ⟨h.1.add h'.1,h.2.add h'.2⟩

theorem AtPoint.sub (h : AtPoint x u a) (h' : AtPoint x v b) :
    AtPoint x (u-v) (a-b) := ⟨h.1.sub h'.1,h.2.sub h'.2⟩

theorem AtPoint.neg (h : AtPoint x u a) : AtPoint x (-u) (-a) := by
  have hh : AtPoint x (0 : K × K) 0 := ⟨specializes_zero x,specializes_zero x⟩
  simpa only [zero_sub] using hh.sub h

theorem AtPoint.area (h : AtPoint x u a) (h' : AtPoint x v b) :
    Specializes x (Polygon.area u v) (Polygon.area a b) :=
  (h.1.mul h'.2).sub (h.2.mul h'.1)

theorem AtPoint.vertex (h : AtPoint x u a) (h' : AtPoint x v b) (s : Shape)
    (i : Fin s.size) : AtPoint x (s.vertex u v i) (s.vertex a b i) := by
  cases s with
  | square =>
    fin_cases i
    · exact h
    · exact h'
    · exact h.neg
    · exact h'.neg
  | hexagon =>
    fin_cases i
    · exact h
    · exact h'
    · exact h'.sub h
    · exact h.neg
    · exact h'.neg
    · exact h.sub h'

theorem at_radius (h : ∀ i, AtPoint x (P i) (A i)) (i : Fin s.size) :
    AtPoint x (radius₂ P π i) (radius₂ A π i) :=
  ((h _).add (h _)).sub ((h _).add (h _))

theorem at_error (h : ∀ i, AtPoint x (P i) (A i)) (i : Fin s.size) :
    AtPoint x (error P π i) (error A π i) :=
  (at_radius h i).sub ((at_radius h 0).vertex (at_radius h 1) s i)

theorem at_slots (h : ∀ i, AtPoint x (P i) (A i))
    (g : ∀ i, AtPoint x (T i) (U i)) (i j : Fin m) :
    AtPoint x (slots P T i j) (slots A U i j) := by
  by_cases he : i=j
  · rw [he,slots_self,slots_self]; exact g _
  rw [slots_off _ he,slots_off _ he]
  exact (h j).sub (h i)

def probes (S : Finset (K × K)) : Finset K :=
  S.image Prod.fst ∪ S.image Prod.snd ∪ (S ×ˢ S).image (fun z => area z.1 z.2)

def Safe (x : σ → ℚ) (S : Finset (K × K)) : Prop :=
  ∀ u ∈ probes S, ∃ a, Specializes x u a ∧ (u ≠ 0 → a ≠ 0)

theorem Safe.point (h : Safe x S) (hu : u ∈ S) :
    ∃ a, AtPoint x u a ∧ (u ≠ 0 → a ≠ 0) := by
  obtain ⟨p,hp,h₁⟩ := h _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem Prod.fst hu)))
  obtain ⟨q,hq,h₂⟩ := h _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.snd hu)))
  refine ⟨(p,q),⟨hp,hq⟩,fun hn he => hn (Prod.ext ?_ ?_)⟩
  · exact by_contra fun hr => h₁ hr (congrArg Prod.fst he)
  exact by_contra fun hr => h₂ hr (congrArg Prod.snd he)

variable [IsFractionRing (MvPolynomial σ ℚ) K]

theorem safe (σ : Type) [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K] (S : Finset (K × K)) : ∃ x : σ → ℚ, Safe x S := by
  obtain ⟨g,hg,hs⟩ := generic_family σ (fun i : probes S => i.val)
  obtain ⟨y,hy,_⟩ := avoid_zeros hg hg
  exact ⟨y,fun u hu => hs y hy ⟨u,hu⟩⟩

theorem Safe.zero (h : Safe x S) (hu : u ∈ S) (ha : AtPoint x u a) (hz : a=0) :
    u = 0 := by
  obtain ⟨p,hp,hn⟩ := h.point hu
  exact by_contra fun he => hn he ((Prod.ext (hp.1.unique ha.1) (hp.2.unique ha.2)).trans hz)

theorem Safe.det (h : Safe x S) (hu : u ∈ S) (hv : v ∈ S)
    (ha : AtPoint x u a) (hb : AtPoint x v b) :
    area u v = 0 ↔ area a b = 0 := by
  have he := ha.area hb
  constructor
  · intro hz
    rw [hz] at he
    exact he.unique (specializes_zero x)
  obtain ⟨z,hz,hn⟩ := h (area u v)
    (mem_union_right _ (mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩))
  exact fun h' => by_contra fun hne => hn hne ((hz.unique he).trans h')

theorem affine_specializes [NeZero (2:K)] (ha : ∀ i, AtPoint x (P i) (A i))
    (hs : Safe x S) (ht : testsAll P ⊆ S) (h : s.Affine A π) : s.Affine P π := by
  apply affine_of_tests
  · exact fun i => hs.zero (ht (test_mem P π i)) (at_error ha _) (test_eq h i)
  intro he
  have hh := (at_radius (π:=π) ha 0).area (at_radius (π:=π) ha 1)
  rw [he] at hh
  exact test_area h (hh.unique (specializes_zero x))

def supply (P T : Fin m → K × K) :=
  univ.image P ∪ univ.image T ∪
    univ.image (fun ij : Fin m × Fin m => slots P T ij.1 ij.2) ∪ testsAll P

theorem Safe.slots_iff (h : Safe x (supply P T)) (ha : ∀ i, AtPoint x (P i) (A i))
    (hu : ∀ i, AtPoint x (T i) (U i)) (i j k l : Fin m) :
    area (slots P T i j) (slots P T k l) = 0 ↔ area (slots A U i j) (slots A U k l) = 0 := by
  have hs (i j) : slots P T i j ∈ supply P T :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
  exact h.det (hs i j) (hs k l) (at_slots ha hu i j) (at_slots ha hu k l)

theorem Filled.specialize (h : Filled P T) (hs : Safe x (supply P T)) :
    ∃ A U, (∀ i, AtPoint x (P i) (A i)) ∧ (∀ i, AtPoint x (T i) (U i)) ∧ Filled A U := by
  have hp (i) : P i ∈ supply P T :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  have ht (i) : T i ∈ supply P T :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
  choose A ha _ using fun i => hs.point (hp i)
  choose U hu hn using fun i => hs.point (ht i)
  refine ⟨A,U,ha,hu,h.size,?_,?_,fun i => hn i (h.nz i),?_⟩
  · intro i j he
    by_contra hij
    have hh := at_slots ha hu i j
    rw [slots_off _ hij,slots_off _ hij,he,sub_self] at hh
    refine (sub_ne_zero.mpr (h.inj.ne (Ne.symm hij))) (hs.zero ?_ hh rfl)
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,?_⟩))
    exact slots_off T hij
  · obtain ⟨i,j,k,hv⟩ := h.wide
    have hij : i ≠ j := by rintro rfl; simp [area] at hv
    have hik : i ≠ k := by rintro rfl; simp [area] at hv
    have he := hs.slots_iff ha hu i j i k
    rw [slots_off _ hij,slots_off _ hik,slots_off _ hij,slots_off _ hik] at he
    exact ⟨i,j,k,he.not.mp hv⟩
  intro i j
  obtain ⟨p,hp⟩ := h.same i j
  exact ⟨p,fun k => (hs.slots_iff ha hu _ _ _ _).mp (hp k)⟩

end StanleyM3.Polygon
