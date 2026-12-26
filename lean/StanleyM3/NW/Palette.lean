module
public import StanleyM3.NW.Main
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Data.PNat.Basic

/-! ## Proper colourings by an unbounded palette

The exponent vector of a monomial records the number of vertices of each
colour. Each fibre is finite, even if the palette is infinite. Relabelling
by an embedding gives a bijection on every corresponding pair of fibres. -/
@[expose] public section
noncomputable section
namespace StanleyM3.NW
open SimpleGraph Finset
open scoped Classical
variable {α β V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def exponents (c : G.Coloring α) : α →₀ ℕ :=
  ∑ v, Finsupp.single (c v) 1

abbrev Fiber (G : SimpleGraph V) (d : α →₀ ℕ) :=
  {c : G.Coloring α // exponents c = d}

theorem color_used (c : G.Coloring α) (v : V) : c v ∈ (exponents c).support := by
  rw [Finsupp.mem_support_iff]
  have h : Finsupp.single (c v) 1 ≤ exponents c :=
    single_le_sum (f:=fun w => Finsupp.single (c w) (1:ℕ))
      (fun _ _ => zero_le) (mem_univ v)
  exact Nat.ne_of_gt (lt_of_lt_of_le (by simp) (h (c v)))

theorem exponents_recolor (c : G.Coloring α) (f : α ↪ β) :
    exponents (G.recolorOfEmbedding f c) = Finsupp.embDomain f (exponents c) := by
  change _ = Finsupp.embDomain.addMonoidHom f (∑ v, Finsupp.single (c v) 1)
  rw [map_sum,exponents]
  exact sum_congr rfl fun v _ => (Finsupp.embDomain_single f (c v) 1).symm

def sendFiber (f : α ↪ β) (d : α →₀ ℕ) :
    Fiber G d → Fiber G (Finsupp.embDomain f d) := fun c =>
  ⟨G.recolorOfEmbedding f c.1,by rw [exponents_recolor,c.2]⟩

theorem sendFiber_bijective (G : SimpleGraph V) (f : α ↪ β) (d : α →₀ ℕ) :
    Function.Bijective (sendFiber (G:=G) f d) := by
  constructor
  · intro a b he
    exact Subtype.ext ((G.recolorOfEmbedding f).injective (congrArg Subtype.val he))
  rintro ⟨c,hc⟩
  have hh (v : V) : ∃ i, f i = c v := by
    have hv := color_used c v
    rw [hc,Finsupp.support_embDomain] at hv
    obtain ⟨i,_,hi⟩ := mem_map.mp hv
    exact ⟨i,hi⟩
  choose a ha using hh
  let c' : G.Coloring α := Coloring.mk a fun {v w} hvw h =>
    c.valid hvw ((ha v).symm.trans ((congrArg f h).trans (ha w)))
  have he : G.recolorOfEmbedding f c' = c := DFunLike.ext _ _ ha
  have he' : exponents c' = d := Finsupp.embDomain_injective f (by
    rw [← exponents_recolor,he,hc])
  exact ⟨⟨c',he'⟩,Subtype.ext he⟩


def fiberEquiv (G : SimpleGraph V) (f : α ↪ β) (d : α →₀ ℕ) :
    Fiber G d ≃ Fiber G (Finsupp.embDomain f d) :=
  Equiv.ofBijective _ (sendFiber_bijective G f d)

theorem finite_palette (d : β →₀ ℕ) :
    ∃ (k : ℕ) (f : Fin k ↪ β) (d' : Fin k →₀ ℕ), Finsupp.embDomain f d' = d := by
  let e := Fintype.equivFin (↥d.support)
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ d.support))
  refine ⟨_,f,(Finsupp.mem_range_embDomain_iff f d).mpr ?_⟩
  intro b hb
  exact ⟨e ⟨b,hb⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩

theorem finite_fiber (G : SimpleGraph V) (d : β →₀ ℕ) : Finite (Fiber G d) := by
  obtain ⟨k,f,d',hd'⟩ := finite_palette d
  rw [← hd']
  exact Finite.of_equiv _ (fiberEquiv G f d')

omit [Fintype V] in
theorem product_monomial (c : G.Coloring α) (s : Finset V) :
    (∏ v ∈ s,MvPolynomial.X (c v)) =
      MvPolynomial.monomial (∑ v ∈ s,Finsupp.single (c v) 1) (1:ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [prod_insert hv,sum_insert hv,add_comm,MvPolynomial.monomial_add_single,
      pow_one,← ih,mul_comm]

theorem coeff_X_fiber (G : SimpleGraph V) {k : ℕ} (d : Fin k →₀ ℕ) :
    (X G k).coeff d = (Nat.card (Fiber G d) : ℚ) := by
  rw [X_apply,MvPolynomial.coeff_sum,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [product_monomial,MvPolynomial.coeff_monomial]
  rw [sum_boole]
  rfl

end StanleyM3.NW
