module
public import StanleyM3.NW.Components

/-! ## Proper colourings and monochromatic constraints

Both sums start with the actual vertices of a finite graph. For a set
of equality constraints on edges, unrestricted assignments to connected
components count each admissible vertex colouring exactly once. -/
@[expose] public section
noncomputable section
namespace StanleyM3.NW
open SimpleGraph Finset Cuts
open scoped Classical
variable {V α A : Type} [Fintype V] [Fintype α] [CommSemiring A]
variable {G : SimpleGraph V}

/-- A bad edge is an unordered pair with equal colours at its endpoints. -/
def bad (f : V → α) (e : Sym2 V) : Prop := (Sym2.map f e).IsDiag

omit [Fintype V] [Fintype α] in
@[simp] theorem bad_pair (f : V → α) (u v : V) : bad f s(u,v) ↔ f u = f v := Iff.rfl

/-- Weighted generating function of Mathlib proper colourings. -/
def coloringSum (G : SimpleGraph V) (x : α → A) : A :=
  ∑ c : G.Coloring α, ∏ v, x (c v)

theorem coloringSum_eq (G : SimpleGraph V) (x : α → A) :
    coloringSum G x = ∑ f : V → α,
      if ∀ e ∈ G.edgeFinset, ¬bad f e then ∏ v, x (f v) else 0 := by
  rw [← sum_filter,coloringSum]
  refine sum_bij (fun c _ => ⇑c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w => exact c.valid (G.mem_edgeSet.mp (mem_edgeFinset.mp he))
  · intro a _ b _ hab
    exact DFunLike.coe_injective hab
  · intro f hf
    have h := (mem_filter.mp hf).2
    exact ⟨Coloring.mk f (fun {v w} hvw =>
      h s(v,w) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvw))),mem_univ _,rfl⟩

omit [Fintype α] in
theorem constant_on_reachable {f : V → α} (h : ∀ e ∈ G.edgeFinset, bad f e)
    {u v : V} (hr : G.Reachable u v) : f u = f v := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail a b _ he ih =>
    exact ih.trans (h s(a,b) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr he)))

omit [Fintype α] in
theorem constant_on_edges (a : ↥(blocks G) → α) :
    ∀ e ∈ G.edgeFinset, bad (a ∘ part G) e := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact congrArg a (part_eq.mpr (G.mem_edgeSet.mp (mem_edgeFinset.mp he)).reachable)

omit [Fintype α] in
theorem color_weight (a : ↥(blocks G) → α) (x : α → A) :
    (∏ c, x (a c) ^ c.val.card) = ∏ v, x ((a ∘ part G) v) := by
  refine Eq.trans ?_ (Finset.prod_fiberwise' univ (part G) (fun c => x (a c)))
  exact prod_congr rfl fun c _ => by rw [part_fiber,prod_const]

/-- A separate colour is chosen for every component, including isolated
vertices and distinct components of the same size. -/
theorem constrainedSum_eq (G : SimpleGraph V) (x : α → A) :
    (∑ f : V → α, if ∀ e ∈ G.edgeFinset, bad f e then ∏ v, x (f v) else 0) =
      ∏ c ∈ blocks G, ∑ i : α, x i ^ c.card := by
  have he : (∏ c ∈ blocks G, ∑ i : α, x i ^ c.card) =
      ∏ c : ↥(blocks G), ∑ i : α, x i ^ c.val.card :=
    (prod_attach (blocks G) (fun c => ∑ i : α, x i ^ c.card)).symm
  rw [he,Fintype.prod_sum,← sum_filter]
  symm
  refine sum_bij (fun a _ => a ∘ part G)
    (fun a _ => mem_filter.mpr ⟨mem_univ _,constant_on_edges a⟩) ?_ ?_
    (fun a _ => color_weight a x)
  · intro a _ b _ hab
    exact (part_surjective G).injective_comp_right hab
  · intro f hf
    obtain ⟨pick,hpick⟩ := (part_surjective G).hasRightInverse
    refine ⟨f ∘ pick,mem_univ _,?_⟩
    funext v
    exact constant_on_reachable (mem_filter.mp hf).2 (part_eq.mp (hpick (part G v)))

variable {B : Type} [CommRing B]

/-- Inclusion-exclusion indexed by the *deleted* sets. Members of the
complementary sets are the events imposed simultaneously. -/
theorem inclusion_exclusion {E : Type} [Fintype E] [DecidableEq E] (s : Finset E) (P : E → Prop) (a : B) :
    (if ∀ e ∈ s, ¬ P e then a else 0) =
      ∑ S ∈ s.powerset, (-1) ^ (s \ S).card *
        (if ∀ e ∈ s \ S, P e then a else 0) := by
  have hp (e : E) : (if ¬ P e then (1 : B) else 0) =
      1 + -(if P e then (1 : B) else 0) := by
    by_cases h : P e <;> simp [h]
  have he : (if ∀ e ∈ s, ¬ P e then a else 0) =
      (∏ e ∈ s, if ¬ P e then (1 : B) else 0) * a := by
    rw [Finset.prod_boole,ite_mul,one_mul,zero_mul]
    congr
  rw [he]
  simp_rw [hp]
  rw [Finset.prod_add,Finset.sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const_one,one_mul,Finset.prod_neg,Finset.prod_boole,
    mul_assoc,ite_mul,one_mul,zero_mul]
  congr

/-- Stanley's power-sum expansion, for every finite simple graph.
The exponent counts edges remaining after each deletion. -/
theorem coloringSum_expansion (G : SimpleGraph V) (x : α → B) :
    coloringSum G x =
      ∑ S ∈ G.edgeFinset.powerset, (-1) ^ (G.deleteEdges ↑S).edgeFinset.card *
        ∏ c ∈ blocks (G.deleteEdges ↑S), ∑ i : α, x i ^ c.card := by
  rw [coloringSum_eq]
  refine Eq.trans (sum_congr rfl fun f _ => inclusion_exclusion G.edgeFinset (bad f) (∏ v, x (f v))) ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← constrainedSum_eq,Finset.mul_sum]
  simp only [edgeFinset_deleteEdges]

end StanleyM3.NW
