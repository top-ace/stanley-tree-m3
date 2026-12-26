module
public import StanleyM3.Obstruction.Weighted

/-! A nonfree variable above k cannot occur in a coefficient of top
marked degree. If its root value vanishes, every marked coefficient
vanishes, including in the small-product cancellation range. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open MvPolynomial (pderiv)
variable {w : Window} {F T D : R} {ν : Exp} {v m n : ℕ}

def Guard (w : Window) (v m : ℕ) (F : R) : Prop :=
  ∀ ν : Exp, F.coeff ν ≠ 0 →
    ν w.a + ν (w.a-w.k) ≤ m ∧ (0 < ν v → ν w.a + ν (w.a-w.k) < m)

theorem Guard.sub (hf : Guard w v m F) (ht : Guard w v m T) : Guard w v m (F-T) := by
  intro ν hn
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at hn
  by_cases he : F.coeff ν = 0
  · exact ht ν (fun hz => hn (by rw [he,hz,sub_zero]))
  exact hf ν he

theorem Guard.mul (hf : Guard w v m F) (ht : Guard w v n T) : Guard w v (m+n) (F*T) := by
  intro ν hn
  rw [MvPolynomial.coeff_mul] at hn
  obtain ⟨⟨μ,κ⟩,hmem,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : μ+κ = ν := mem_antidiagonal.mp hmem
  have hm := hf μ (left_ne_zero_of_mul hne)
  have hn := ht κ (right_ne_zero_of_mul hne)
  simp only [← he,Finsupp.add_apply]
  omega

theorem Guard.part (hf : Guard w v m F) (d : ℕ → ℕ) (t : ℕ) : Guard w v m (M3.part d t F) := by
  intro ν hn
  apply hf
  intro he
  simp [part_coeff,he] at hn

theorem guard_single (hv : w.k < v) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    (hf : (wt F).natDegree ≤ w.a) : Guard w v 1 F := by
  intro ν hn
  refine ⟨markBound_single hf ν hn,?_⟩
  intro hν
  obtain ⟨μ,he⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (show 1 ≤ ν v from hν))
  have hw := coeff_weight_le hf hn
  rw [he,map_add,orig_single,mul_one] at hw
  rw [he,Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne ha.symm,
    Finsupp.single_eq_of_ne hz.symm,zero_add,zero_add]
  by_contra! hh
  have ht := (Nat.le_mul_of_pos_right (w.a-w.k) hh).trans (orig_mark_min w μ)
  omega

theorem guard_forest (hv : w.k < v) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    {l : Multiset RTree} (hl : ∀ x ∈ l, x.order = w.a) : Guard w v l.card (forest l) := by
  induction l using Multiset.induction_on with
  | empty =>
    intro ν hn
    simp [MvPolynomial.coeff_one] at hn
    subst ν
    simp
  | cons x l ih =>
    rw [forest_cons,Multiset.card_cons,Nat.add_comm]
    exact (guard_single hv ha hz ((bounds x).1.trans_eq (hl x (by simp)))).mul
      (ih fun y hy => hl y (Multiset.mem_cons_of_mem hy))

theorem Guard.noTop (hg : Guard w v (w.n+3) T) (hν : clean w ν) (hp : 0 < ν v) :
    NoTop w ν T := by
  intro i hi
  by_contra hn
  have hv : 0 < marked w ν (w.n+3) i v := by
    simp only [marked,Finsupp.add_apply]; omega
  have hh := (hg _ hn).2 hv
  rw [marked_x hν,marked_z hν] at hh
  omega

theorem Equation.zero_low (h : Equation w F T D) (hν : clean w ν) (hk : w.k ≤ orig ν)
    (hw : orig ν ≤ w.s) (he : collected w (pick w ν T) = 0) :
    ∀ d ≤ w.n+2, ∀ i ≤ d, pick w ν T d i = 0 := by
  have hs := h.low_value hν hk hw
  have hn : (w.weightBit : ℚ[X]) ≠ 0 := by unfold Window.weightBit; split <;> simp
  have hd := (mul_eq_zero.mp (hs.symm.trans he)).resolve_right (pow_ne_zero _ hn)
  have hz := (mul_eq_zero.mp (C_eq_zero.mp hd)).resolve_right
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hu (d : ℕ) (hh : d ≤ w.n+2) : rowPoly w ν (T*factor w w.η) d = 0 := by
    have hr := h.low_row hw hh
    rw [h.eq,row_add,minor_power hν h.minor hk,hz,map_zero,map_zero,zero_mul,zero_mul,
      add_zero] at hr
    exact hr
  have ht (d : ℕ) (hh : d ≤ w.n+2) : rowPoly w ν T d = 0 := by
    induction d with
    | zero => rw [← row_factor_zero hν _ w.η,hu 0 hh]
    | succ d ih =>
      have hr := hu (d+1) hh
      rw [row_factor hν,ih (by omega),zero_mul,add_zero] at hr
      exact hr
  intro d hd i hi
  rw [← row_coeff _ _ _ hi,ht d hd,coeff_zero,eval_zero]

theorem Equation.zero_all (h : Equation w F T D) (hν : clean w ν) (hk : w.k ≤ orig ν)
    (ht : MarkBound w (w.n+3) T) (hz : NoTop w ν T) (he : (rootMap w T).coeff ν = 0) :
    ∀ d, ∀ i ≤ d, pick w ν T d i = 0 := by
  rw [ht.value hν,sum_range_succ,piece_zero hz,add_zero] at he
  intro d i hi
  rcases lt_trichotomy d (w.n+3) with hd|hd|hd
  · rcases le_or_gt (orig ν) w.s with hw|hw
    · exact h.zero_low hν hk hw he d (by omega) i hi
    exact interval_injective (w := w) (W := orig ν)
      (fun _ hd _ hi hn => h.allowed hν hk hw hz hd hi hn) he d (by omega) i hi
  · subst d; exact hz i hi
  exact ht.below hν hd hi


theorem absent_root (hv : v ≠ w.a) (hz : v ≠ w.a-w.k) (hν : 0 < ν v)
    (hs : pderiv v (subst w.a (-factor w w.ε) T) = 0) : (rootMap w T).coeff ν = 0 := by
  rw [← rootMap_subst]
  by_contra he
  obtain ⟨i,j,hh⟩ := projectPair_source w.diff he
  have hi := no_var_coeff hs hh
  simp only [tag,Finsupp.add_apply,Finsupp.single_eq_of_ne hv,Finsupp.single_eq_of_ne hz,
    add_zero] at hi
  exact hν.ne' hi

theorem Signal.absent {c : ℕ → ℕ} {t : ℕ} (h : Signal w c t T)
    (hv : w.k < v) (ha : v ≠ w.a) (hz : v ≠ w.a-w.k)
    (hg : Guard w v (w.n+3) T) (hs : pderiv v (subst w.a (-factor w w.ε) T) = 0) :
    pderiv v T = 0 := by
  obtain ⟨F,D,hE⟩ := h.equation
  by_contra hn
  obtain ⟨μ,hμ⟩ := MvPolynomial.ne_zero_iff.mp hn
  rw [MvPolynomial.coeff_pderiv] at hμ
  let κ := μ + Finsupp.single v 1
  have hk : T.coeff κ ≠ 0 := left_ne_zero_of_mul hμ
  have hp : 0 < κ v := by simp [κ]
  obtain ⟨ν,hν,he⟩ := tag_decompose w.diff κ
  have hp' : 0 < ν v := by
    rw [he] at hp
    simpa only [tag,Finsupp.add_apply,Finsupp.single_eq_of_ne ha,Finsupp.single_eq_of_ne hz,
      add_zero] using hp
  have hw : w.k ≤ orig ν := by
    obtain ⟨ρ,hρ⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (show 1 ≤ ν v from hp'))
    rw [hρ,map_add,orig_single,mul_one]
    omega
  have hh := hE.zero_all hν hw h.marks (hg.noTop hν hp') (absent_root ha hz hp' hs)
    (κ w.a + κ (w.a-w.k)) (κ (w.a-w.k)) (by omega)
  rw [pick,marked,Nat.add_sub_cancel] at hh
  exact hk ((congrArg (fun e => T.coeff e) he).trans hh)



theorem pd_substitute {i : ℕ} (hi : v ≠ i) (hf : pderiv v F = 0) (G : R) :
    pderiv v (subst i F G) = subst i F (pderiv v G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add G H hg hh => rw [map_add,map_add,hg,hh,map_add,map_add]
  | mul_X G j hg =>
    rw [map_mul,MvPolynomial.pderiv_mul,hg,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    by_cases e : j = i
    · subst j; rw [subst_at,hf,MvPolynomial.pderiv_X_of_ne hi.symm,map_zero]
    rw [subst_ne _ e]
    by_cases h : j = v
    · subst j; rw [MvPolynomial.pderiv_X_self,map_one]
    rw [MvPolynomial.pderiv_X_of_ne h,map_zero]

theorem pd_prod_zero {ι : Type} (s : Finset ι) (f : ι → R)
    (hf : ∀ i, pderiv v (f i) = 0) : pderiv v (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,MvPolynomial.pderiv_mul,hf,ih,zero_mul,mul_zero,zero_add]

namespace Candidates.Run
variable {g : Candidates} {u : g.Run g.lastCost}

theorem S_product (ht : u.t = g.m) :
    u.S = (∏ i, g.f false i) - ∏ i, g.f true i := by
  have he := congrArg (eval 0) (matched ht)
  simpa only [eval_sub,g.Peval,add_zero,eval_C] using he.symm

theorem S_absent (ht : u.t = g.m) (hv : g.r < v) (hz : v ≠ g.z) : pderiv v u.S = 0 := by
  rw [S_product ht,map_sub,pd_prod_zero _ _ (fun i => g.f_other false i hv hz),
    pd_prod_zero _ _ (fun i => g.f_other true i hv hz),sub_zero]

theorem T_absent (ht : u.t = g.m) (hv : g.r < v) (ha : v ≠ g.a) (hz : v ≠ g.z) :
    pderiv v u.output = 0 := by
  apply (u.signal g.last_direction.k g.last_direction.r).absent (v := v) (g.kr.trans hv) ha hz
  · have hl := guard_forest (w := u.w) (v := v) (g.kr.trans hv) ha hz g.cmp.left
    have hh := guard_forest (w := u.w) (v := v) (g.kr.trans hv) ha hz g.cmp.right
    rw [g.cmp.lenL] at hl
    rw [g.cmp.lenR] at hh
    rw [u.first_weight]
    exact (hl.sub hh).part _ _
  rw [u.factor_eq]
  exact S_absent ht hv hz

theorem derivative_absent (ht : u.t = g.m) (hv : g.r < v) (ha : v ≠ g.a) (hz : v ≠ g.z) :
    pderiv v u.Tdot = 0 := by
  have h₀ : pderiv v (-M3.origin g.a g.k u.eps) = 0 := by
    simp [M3.origin,p,MvPolynomial.pderiv_X_of_ne (show g.a-g.k ≠ v from hz.symm)]
  rw [Tdot,atRoot,pd_substitute ha h₀,MvPolynomial.pderiv_comm,T_absent ht hv ha hz,
    map_zero,map_zero]

end Candidates.Run


end StanleyM3.Obstruction
