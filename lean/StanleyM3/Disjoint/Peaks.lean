module
public import StanleyM3.Disjoint.Path2

/-! The first nonzero projected product, with exact contact cost.
A second use of the same coefficient calculation counts parallel
directions in its leading form. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}
variable {K : Type} [CommRing K] [IsDomain K] {F G : K[X]} {a b : K}

structure Peak (F : K[X]) (n : ℕ) (a : K) : Prop where
  dvd : X^n ∣ F
  coeff : F.coeff n = a
  ne : a ≠ 0

omit [IsDomain K] in
theorem Peak.neg (h : Peak F n a) : Peak (-F) n (-a) :=
  ⟨dvd_neg.mpr h.dvd,by rw [coeff_neg,h.coeff],neg_ne_zero.mpr h.ne⟩

theorem Peak.mul (h : Peak F n a) (g : Peak G t b) :
    Peak (F*G) (n+t) (a*b) := by
  refine ⟨by rw [pow_add];exact mul_dvd_mul h.dvd g.dvd,?_,mul_ne_zero h.ne g.ne⟩
  obtain ⟨A,hA⟩ := h.dvd
  obtain ⟨B,hB⟩ := g.dvd
  rw [← h.coeff,← g.coeff,hA,hB,mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',
    coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,Nat.sub_self,Nat.sub_self,Obstruction.mul_0]

theorem Peak.prod {F : Fin m → K[X]} {n : Fin m → ℕ} {a : Fin m → K}
    (I : Finset (Fin m)) (h : ∀ i ∈ I, Peak (F i) (n i) (a i)) :
    Peak (∏ i ∈ I, F i) (∑ i ∈ I, n i) (∏ i ∈ I, a i) := by
  induction I using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp,one_ne_zero⟩
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

omit [IsDomain K] in
theorem Peak.low (h : Peak F n a) (ht : t<n) : F.coeff t=0 :=
  X_pow_dvd_iff.mp h.dvd _ ht

omit [IsDomain K] in
theorem Peak.agree (h : Peak F n a) (g : Peak G t b) (hc : Close N F G) (hn : n<N) :
    t=n ∧ b=a := by
  have he : t=n := by
    rcases lt_trichotomy t n with ht|ht|ht
    · exact (g.ne (by rw [← g.coeff,← hc.coeff (ht.trans hn),h.low ht])).elim
    · exact ht
    exact (h.ne (by rw [← h.coeff,hc.coeff hn,g.low ht])).elim
  subst t
  rw [← g.coeff,← h.coeff,hc.coeff hn]
  exact ⟨rfl,rfl⟩

omit [IsDomain K] in
theorem Peak.index (h : Peak F n a) : F.natTrailingDegree=n := by
  have hn : F ≠ 0 := by intro hh; exact h.ne (by rw [← h.coeff,hh,coeff_zero])
  refine le_antisymm (natTrailingDegree_le_of_ne_zero (h.coeff.trans_ne h.ne)) ?_
  exact le_of_not_gt fun he => trailingCoeff_ne_zero.mpr hn (h.low he)

theorem projected_peak (h : Contact n x₀ y₀) (x : V) (hd : d ≠ 0) :
    Peak (view x d x₀ - view x d y₀) n (proj d (coord y₀ n - coord x₀ n)) :=
  ⟨view_low h.low x d,view_sub ..,proj_ne hd (sub_ne_zero.mpr h.hit.symm)⟩

theorem projected_order (hd : d ≠ 0) (hv : v ≠ 0) :
    ∃ a, Peak (proj d v) (if det d v=0 then 1 else 0) a := by
  by_cases h : det d v=0
  · rw [ite_eq_left h,proj,h,map_zero,zero_add]
    exact ⟨dot d v,by rw [pow_one]; exact dvd_mul_left _ _,by simp,dot_nonzero hd hv h⟩
  rw [ite_eq_right h]
  exact ⟨det d v,by simp,by simp [proj],h⟩

theorem order_count (hd : d ≠ 0) (hn : ∀ i, A i ≠ 0) :
    (∏ i, proj d (A i)).natTrailingDegree = count d A := by
  choose a h using fun i => projected_order hd (hn i)
  have hh := (Peak.prod univ (fun i _ => h i)).index
  rwa [← sum_filter,sum_const,smul_eq_mul,mul_one] at hh

theorem order_reverse (hd : d ≠ 0) (hn : ∀ i, A i ≠ 0) :
    (∏ i, -proj d (A i)).natTrailingDegree = count d A := by
  choose a h using fun i => projected_order hd (hn i)
  have hh := (Peak.prod univ (fun i _ => (h i).neg)).index
  rwa [← sum_filter,sum_const,smul_eq_mul,mul_one] at hh


namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem nonzero (i j : Fin m) : diff A₀ B₀ δ i j ≠ 0 :=
  sub_ne_zero.mpr (g.hit _ _).hit.symm

theorem peak_row (x : V) (hd : d ≠ 0) (i : Fin m) :
    Peak (row (view x d ∘ A₀) (view x d ∘ B₀) i)
      (∑ j, δ i j) (∏ j, proj d (diff A₀ B₀ δ i j)) :=
  Peak.prod univ (fun j _ => projected_peak (g.hit i j) x hd)

theorem peak_col (x : V) (hd : d ≠ 0) (j : Fin m) :
    Peak (col (view x d ∘ A₀) (view x d ∘ B₀) j)
      (∑ i, δ i j) (∏ i, -proj d (diff A₀ B₀ δ i j)) := by
  apply Peak.prod
  intro i _
  rw [Function.comp_apply,Function.comp_apply,← neg_sub]
  exact (projected_peak (g.hit i j) x hd).neg

theorem row_sum (i : Fin m) : ∑ j, δ i j = l := by
  obtain ⟨k,hk⟩ := g.total
  have hd : (1,0) ≠ (0 : V) := by simp
  have h := (g.peak_row 0 hd k).agree (g.peak_row 0 hd i)
    ((g.power.projection 0 _).rows k i) (hk.trans_lt g.budget)
  exact h.1.trans hk

theorem col_sum (j : Fin m) : ∑ i, δ i j = l := by
  obtain ⟨k,hk⟩ := g.total
  have hd : (1,0) ≠ (0 : V) := by simp
  have h := (g.peak_row 0 hd k).neg.agree (g.peak_col 0 hd j)
    ((g.power.projection 0 _).cols k j) (hk.trans_lt g.budget)
  exact h.1.trans hk

theorem deck : Deck (ground A₀) (ground B₀) (diff A₀ B₀ δ) := by
  refine ⟨g.size,g.wide,g.nonzero,fun i j h => ?_,?_,?_⟩
  · rw [diff,((g.hit i j).zero).mpr h]; rfl
  · intro d hd i j
    have hh := (g.peak_row 0 hd i).agree (g.peak_row 0 hd j)
      ((g.power.projection 0 _).rows i j) ((g.row_sum i).trans_lt g.budget)
    rw [← order_count hd (g.nonzero i),← order_count hd (g.nonzero j),hh.2]
  intro d hd i j
  have hh := (g.peak_row 0 hd i).neg.agree (g.peak_col 0 hd j)
    ((g.power.projection 0 _).cols i j) ((g.row_sum i).trans_lt g.budget)
  rw [← order_count hd (g.nonzero i),← order_reverse hd (fun z => g.nonzero z j),hh.2,
    natTrailingDegree_neg]

end Frame

end StanleyM3.Disjoint.Plot
