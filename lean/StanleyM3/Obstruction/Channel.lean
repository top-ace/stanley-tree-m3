module
public import StanleyM3.Obstruction.RootValue

/-! Extraction at a fixed monomial in the other variables, P=1, v=βU.
Here X=y is the inner variable and Y=v the outer one. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {w : Window} {c : ℕ → ℕ} {t m j : ℕ} {ν : Exp} {f : R} {β : ℚ}

def HasCost {B : Type} [CommRing B] (c : ℕ → ℕ) (t : ℕ) (f : MvPolynomial ℕ B) : Prop :=
  ∀ ν : Exp, f.coeff ν ≠ 0 → Finsupp.weight c ν = t

theorem cost_part (c : ℕ → ℕ) (t : ℕ) (f : R) : HasCost c t (M3.part c t f) := by
  intro ν hv
  by_contra he
  exact hv (by rw [part_coeff,ite_eq_right he])

theorem HasCost.derivative (h : HasCost c t f) {a : ℕ} (ha : c a = 0) :
    HasCost c t (MvPolynomial.pderiv a f) := by
  intro ν hv
  rw [MvPolynomial.coeff_pderiv] at hv
  have h₁ := h _ (left_ne_zero_of_mul hv)
  simpa only [map_add,Finsupp.weight_single,ha,smul_zero,add_zero] using h₁

theorem tag_cost (c : ℕ → ℕ) (a z : ℕ) (ν : Exp) (j k : ℕ) :
    Finsupp.weight c (tag a z ν j k) = Finsupp.weight c ν + c a*j + c z*k := by
  rw [tag,map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,smul_eq_mul,
    smul_eq_mul,Nat.mul_comm j,Nat.mul_comm k]

/-- Both marked variables are free, both labelled variables have cost one. -/
structure UnitCosts (w : Window) (c : ℕ → ℕ) : Prop where
  x : c w.a = 0
  z : c (w.a-w.k) = 0
  k : c w.k = 1
  r : c w.r = 1

theorem UnitCosts.root (h : UnitCosts w c) (hf : HasCost c t f) :
    HasCost c t (rootMap w f) := by
  intro ν hv
  obtain ⟨i,j,hne⟩ := projectPair_source w.diff hv
  have he := hf _ hne
  simpa only [tag_cost,h.x,h.z,zero_mul,add_zero] using he

abbrev ChannelRing := MvPolynomial ℕ ℚ[X][Y]

def channel (w : Window) (β : ℚ) : Result →ₐ[ℚ[X]] ChannelRing :=
  projectPair w.k w.r 1 (C (C β⁻¹) * Y)

def gather (w : Window) (β : ℚ) : R →+* ChannelRing :=
  (channel w β).toRingHom.comp (rootMap w).toRingHom

theorem gather_apply (w : Window) (β : ℚ) (f : R) :
    gather w β f = channel w β (rootMap w f) := rfl

def eligible (w : Window) (ν : Exp) : Prop := clean w ν ∧ bare w.k w.r ν

theorem Window.kne (w : Window) : w.k ≠ w.r := w.kr.ne

theorem eligible.clean_tag (hν : eligible w ν) (j k : ℕ) :
    clean w (tag w.k w.r ν j k) := by
  have h := w.kr
  have h' := w.ra
  have hn : w.a ≠ w.r := by omega
  have hn' : w.a ≠ w.k := by omega
  have hz : w.a-w.k ≠ w.r := by omega
  have hz' : w.a-w.k ≠ w.k := by omega
  simp only [clean,tag,Finsupp.add_apply,hν.1.1,hν.1.2,Finsupp.single_eq_of_ne hn,
    Finsupp.single_eq_of_ne hn',Finsupp.single_eq_of_ne hz,Finsupp.single_eq_of_ne hz',
    add_zero,and_self]

theorem gather_eligible (he : (gather w β f).coeff ν ≠ 0) : eligible w ν := by
  have hne := projectPair_clean_coeff w.kne he
  obtain ⟨j,k,h⟩ := projectPair_source w.kne he
  have h₁ := projectPair_clean_coeff w.diff h
  unfold bare tag at h₁
  simp only [Finsupp.add_apply,Nat.add_eq_zero_iff] at h₁
  exact ⟨⟨h₁.1.1.1,h₁.2.1.1⟩,hne⟩

theorem UnitCosts.tag_weight (h : UnitCosts w c) (hf : HasCost c t f)
    {j k : ℕ} (he : (rootMap w f).coeff (tag w.k w.r ν j k) ≠ 0) :
    Finsupp.weight c ν + j + k = t := by
  have hh := h.root hf _ he
  rwa [tag_cost,h.k,h.r,one_mul,one_mul] at hh

theorem UnitCosts.weight_le (h : UnitCosts w c) (hf : HasCost c t f)
    (he : (gather w β f).coeff ν ≠ 0) : Finsupp.weight c ν ≤ t := by
  obtain ⟨j,k,hk⟩ := projectPair_source w.kne he
  have := h.tag_weight hf hk
  omega

theorem UnitCosts.channel_select (h : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) :
    (gather w β f).coeff ν =
      select w.k w.r 1 (C (C β⁻¹)*Y) ν (rootMap w f) m := by
  apply projectPair_homogeneous w.kne hν.2
  intro j k he
  have := h.tag_weight hf he
  omega

theorem UnitCosts.channel_coeff (h : UnitCosts w c) (hf : HasCost c t f)
    (hν : eligible w ν) (hm : Finsupp.weight c ν + m = t) (β : ℚ) (j : ℕ) :
    ((gather w β f).coeff ν).coeff j =
      if j ≤ m then C (β⁻¹^j) * (rootMap w f).coeff (tag w.k w.r ν (m-j) j) else 0 := by
  rw [h.channel_select hf hν hm,select,finsetSum_coeff]
  have hp (i : ℕ) (a : ℚ[X]) :
      ((algebraMap ℚ[X] ℚ[X][Y] a) * (1:ℚ[X][Y])^(m-i) * (C (C β⁻¹)*Y)^i).coeff j =
        if j=i then C (β⁻¹^i) * a else 0 := by
    rw [one_pow,mul_one,mul_pow,← map_pow,← mul_assoc]
    change (C a * C ((C β⁻¹)^i) * Y^i).coeff j = _
    rw [← map_mul,coeff_C_mul_X_pow,mul_comm a,map_pow]
  simp_rw [hp]
  simp only [sum_ite_eq,mem_range,Nat.lt_succ_iff]

end StanleyM3.Obstruction
