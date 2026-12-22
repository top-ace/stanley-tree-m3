module
public import StanleyM3.HFT.InitialForm
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
@[expose] public section
open Polynomial
noncomputable section
namespace StanleyM3.HFT.Unused
variable {K E : Type} [Field K] [Field E] [Algebra K E] {h : ℕ}

def partner (q : E) (a : K[X] × K) : E[X] :=
  a.1.map (algebraMap K E) + C (algebraMap K E a.2 * q)

theorem algebraic_eval {t : E} (ht : IsAlgebraic K t) (P : K[X]) :
    IsAlgebraic K (aeval t P) := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact isAlgebraic_algebraMap _
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | monomial n a _ =>
    rw [map_mul,map_pow,aeval_C,aeval_X]
    exact (isAlgebraic_algebraMap _).mul (ht.pow _)

theorem solve_parameter {q t : E} (ht : Transcendental K t)
    {a : K[X] × K} (ha : Good h a) (he : (partner q a).eval t = 0) :
    ∃ u : K[X], u.natDegree ≤ h ∧ u.coeff h = -1 ∧ aeval t u = q := by
  rw [partner,eval_add,eval_map,eval_C,← aeval_def] at he
  have hn : a.2 ≠ 0 := by
    intro e
    rw [e,map_zero,zero_mul,add_zero] at he
    exact ha.1 (transcendental_iff_injective.mp ht (he.trans (map_zero _).symm))
  obtain ⟨hd,hc⟩ := ha.2.resolve_left hn
  refine ⟨C (-a.2⁻¹)*a.1,(natDegree_C_mul_le _ _).trans hd,?_,?_⟩
  · rw [coeff_C_mul,hc,neg_mul,inv_mul_cancel₀ hn]
  · rw [map_mul,aeval_C,eq_neg_of_add_eq_zero_left he,map_neg,map_inv₀,neg_mul_neg,
      inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hn)]

theorem lift_dvd {P : K[X]} (hm : P.Monic) (hr : 0 < P.natDegree)
    {t : E} (ht : Transcendental K t) (u : K[X]) (s : Multiset (K[X] × K))
    (hd : P.map (algebraMap K E) - C (aeval t P) ∣ (s.map (partner (aeval t u))).prod) :
    P.map C - C P ∣ (s.map (liftPartner u)).prod := by
  let φ : K[X] →+* E := (aeval t).toRingHom
  have e : φ.comp C = algebraMap K E := RingHom.ext (aeval_C t)
  have hm' : (P.map C - C P).Monic := (hm.map C).sub_of_left (degree_lt_degree
    (by rw [hm.natDegree_map,natDegree_C]; exact hr))
  rw [← modByMonic_eq_zero_iff_dvd hm']
  apply Polynomial.map_injective φ (transcendental_iff_injective.mp ht)
  rw [map_modByMonic φ hm',Polynomial.map_zero,modByMonic_eq_zero_iff_dvd (hm'.map φ),
    Polynomial.map_sub,Polynomial.map_map,e,Polynomial.map_C,Polynomial.map_multiset_prod,
    Multiset.map_map]
  have hh : Polynomial.map φ ∘ liftPartner u = partner (aeval t u) := by
    funext a
    rw [Function.comp_apply,liftPartner,partner,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_map,e,map_mul,← RingHom.comp_apply φ C,e]
    rfl
  rw [hh]
  exact hd

/-- Descend one index. A translated constant that were transcendental
would give a transcendental root t. A single partner then expresses
the unused parameter as u(t), with top term -t^h. -/
theorem step [CharZero E] [IsAlgClosed E] {P : K[X]} (hm : P.Monic)
    (hh : 0 < h) (hr : h < P.natDegree) (q w : E) (s : Multiset (K[X] × K))
    (hs : ∀ a ∈ s, Good h a)
    (hd : P.map (algebraMap K E) + C w ∣ (s.map (partner q)).prod) :
    IsAlgebraic K w := by
  by_contra hw
  have hn : 0 < P.natDegree := hh.trans hr
  have he : (P.map (algebraMap K E) + C w).degree ≠ 0 := by
    intro h0
    have e : (P.map (algebraMap K E) + C w).natDegree = 0 := by rw [natDegree,h0]; rfl
    rw [natDegree_add_C,hm.natDegree_map] at e
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ he
  rw [IsRoot.def,eval_add,eval_map,eval_C,← aeval_def] at ht
  have ew : w = -aeval t P := eq_neg_of_add_eq_zero_right ht
  have htr : Transcendental K t := fun h0 => hw (ew.symm ▸ (algebraic_eval h0 P).neg)
  have hz : ((s.map (partner q)).prod).eval t = 0 := by
    obtain ⟨B,hB⟩ := hd
    rw [hB,eval_mul,eval_add,eval_map,eval_C,← aeval_def,ht,zero_mul]
  change evalRingHom t _ = _ at hz
  rw [_root_.map_multiset_prod,Multiset.map_map,Multiset.prod_eq_zero_iff] at hz
  obtain ⟨a,ha,ea⟩ := Multiset.mem_map.mp hz
  obtain ⟨u,hu,eu,rfl⟩ := solve_parameter htr (hs a ha) ea
  rw [ew,map_neg,← sub_eq_add_neg] at hd
  have hd' := lift_dvd hm hn htr u s hd
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_root (cyclotomic P.natDegree E)
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr hn).ne')
  let _ : NeZero (P.natDegree : E) := ⟨by exact_mod_cast hn.ne'⟩
  have hζ' := isRoot_cyclotomic_iff.mp hζ
  apply no_product P hm hn (algebraMap K E) ζ hζ'.pow_eq_one _ _ hd'
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
  exact nonvanishing _ ζ (hζ'.ne_zero hn.ne') (hζ'.pow_ne_one_of_pos_of_lt hh.ne' hr)
    u hu eu a (hs a ha)

end StanleyM3.HFT.Unused
