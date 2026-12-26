module
public import StanleyM3.Obstruction.CoreEval

/-! Partial agreement of the two rows at the common labels.
The off-diagonal leading form is the same after rescaling. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (cost part tailQ)
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self)
variable {g : Candidates} {d : ℕ → ℕ} {e : ℕ} {β : ℚ} {u : g.Run d}

theorem line_z (w : Window) (β : ℚ) : pderiv (w.a-w.k) (line w β) = p w.k := by
  have := w.half
  have := w.ra
  simp [line,p,pderiv_X_of_ne (show w.k ≠ w.a-w.k by omega),pderiv_X_of_ne w.ra.ne]

theorem line_ne (w : Window) (β : ℚ) : line w β ≠ 0 := by
  intro hz
  have he := line_z w β
  rw [hz,map_zero] at he
  exact MvPolynomial.X_ne_zero w.k he.symm

theorem sc_ne {c : ℚ} (h : c ≠ 0) : sc c ≠ 0 := by
  simpa [sc] using h

structure Aligned (g : Candidates) (β : ℚ) : Prop where
  shared : ∃ a, ∀ i, g.leftLast i = a + β*g.b i ∧ g.rightLast i = a + β*g.b i

theorem Aligned.ne (h : Aligned g β) : β ≠ 0 := by
  obtain ⟨_,he⟩ := h.shared
  exact (g.limits.affine_bound g.paired g.cmp.toPair he).1

theorem Aligned.pack (h : Aligned g β) (u : g.Run d) : Packing u.w := by
  obtain ⟨_,he⟩ := h.shared
  exact u.packing he

theorem Aligned.form (h : Aligned g β) (u : g.Run d) :
    ∃ b : R, ∀ σ i, lin g (g.branch σ i) = b + sc (g.b i) * line u.w β := by
  obtain ⟨a,ha⟩ := h.shared
  refine ⟨sc a * p g.r,?_⟩
  intro σ i
  have he : (Path.number (g.branch σ i) g.k : ℚ) = g.b i := by
    cases σ
    · exact g.left_label i
    exact g.right_label i
  have hr : (Path.number (g.branch σ i) g.r : ℚ) = a + β*g.b i := by
    cases σ
    · exact (ha i).1
    exact (ha i).2
  have hh (n : ℕ) : (n : R) = sc n := (map_natCast _ _).symm
  change lin g _ = _ + _ * (p g.k * (1+p g.z) + sc β * p g.r)
  rw [lin,hh,hh,he,hr]
  simp only [sc,map_add,map_mul]
  ring

/-- Cost differences start at order e with the common direction L. -/
structure Leading (u : g.Run d) (e : ℕ) (β : ℚ) : Prop where
  dvd : ∀ σ τ i j, X^e ∣ u.A τ j - u.A σ i
  first : ∀ σ τ i j, row d e (g.branch τ j) - row d e (g.branch σ i) =
    sc (g.b j-g.b i) * line u.w β

theorem Aligned.leading (h : Aligned g β) (u : g.Run d) (hd : Direction g d e)
    (hh : ∀ t, 0 < t → t < e → ∀ x ∈ g.B, ∀ y ∈ g.B, row d t x = row d t y) :
    Leading u e β := by
  constructor
  · intro σ τ i j
    apply X_pow_dvd_iff.mpr
    intro t ht
    rw [coeff_sub]
    rcases t.eq_zero_or_pos with rfl|ht'
    · have he := (u.A_zero σ i).trans (u.A_zero τ j).symm
      rw [coeff_neg,coeff_neg,neg_inj] at he
      rw [he,sub_self]
    exact sub_eq_zero.mpr (hh _ ht' ht _ (g.mem τ j) _ (g.mem σ i))
  intro σ τ i j
  obtain ⟨b,he⟩ := h.form u
  rw [row,row,hd.difference (g.mem σ i) (g.mem τ j),he,he]
  unfold sc
  rw [map_sub]
  ring

theorem Aligned.final (h : Aligned g β) (u : g.Run g.finalCost) : Leading u 1 β :=
  h.leading u g.final_direction (by intros; omega)

theorem Aligned.probe (h : Aligned g β) (u : g.Run g.probeCost) : Leading u 4 β := by
  refine h.leading u g.probe_direction ?_
  intro t ht ht' x hx y hy
  by_cases h3 : t = 3
  · subst t; exact g.probe_three hy hx
  rw [row,row,g.probe_small ht (by omega),g.probe_small ht (by omega)]

namespace Candidates.Run
variable (u : g.Run d)

def weight (i : Fin g.m) : ℚ := -∏ j ∈ g.others i, (g.b j - g.b i)

theorem weight_ne (i : Fin g.m) : weight (g := g) i ≠ 0 :=
  neg_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ hj => g.other hj)

def normal (i : Fin g.m) : R[X] := C (sc (weight i)) * (u.A true i - u.A false i)
def off (e : ℕ) (σ : Bool) (i j : Fin g.m) : R[X] :=
  C (sc ((g.b j - g.b i)⁻¹)) * skipCost e (u.A (!σ) j - u.A σ i)
def offProd (e : ℕ) (σ : Bool) (i : Fin g.m) : R[X] :=
  ∏ j ∈ g.others i, u.off e σ i j

theorem normal_coeff (i : Fin g.m) (t : ℕ) :
    (u.normal i).coeff t = sc (weight i) * diag g d i t := by
  rw [normal,coeff_C_mul,coeff_sub]; rfl

theorem off_coeff (e : ℕ) (σ : Bool) (i j : Fin g.m) (t : ℕ) :
    (u.off e σ i j).coeff t = sc ((g.b j-g.b i)⁻¹) *
      (row d (e+t) (g.branch (!σ) j) - row d (e+t) (g.branch σ i)) := by
  rw [off,coeff_C_mul,skipCost_coeff,coeff_sub]; rfl

end Candidates.Run

namespace Leading
variable (h : Leading u e β)

include h in
theorem off_zero (σ : Bool) (i j : Fin g.m) (hj : j ∈ g.others i) :
    (u.off e σ i j).coeff 0 = line u.w β := by
  rw [u.off_coeff,Nat.add_zero,h.first,← mul_assoc]
  simp only [sc,← map_mul,inv_mul_cancel₀ (g.other hj),map_one,one_mul]

include h in
theorem prod_zero (σ : Bool) (i : Fin g.m) :
    (u.offProd e σ i).coeff 0 = line u.w β ^ (g.n+2) := by
  rw [Candidates.Run.offProd,product_0,prod_congr rfl (h.off_zero σ i),prod_const,g.card_others]

include h in
theorem restore (σ : Bool) (i j : Fin g.m) (hj : j ∈ g.others i) :
    u.A (!σ) j - u.A σ i = X^e * C (sc (g.b j-g.b i)) * u.off e σ i j := by
  rw [Candidates.Run.off,mul_assoc,← mul_assoc (C _),← map_mul]
  simp only [sc,← map_mul,mul_inv_cancel₀ (g.other hj),map_one,one_mul]
  exact (skipCost_restore (h.dvd ..)).symm

include h in
theorem expand (σ : Bool) (i : Fin g.m) :
    u.F.eval (-u.A σ i) =
      X^(e*(g.n+2)) * (u.normal i * u.offProd e σ i) := by
  rw [u.F_cross,prod_congr rfl (h.restore σ i),prod_mul_distrib,prod_mul_distrib,prod_const,
    g.card_others,← pow_mul,Candidates.Run.normal,Candidates.Run.weight,Candidates.Run.offProd]
  simp only [sc,map_neg,map_prod]
  ring

end Leading



namespace Candidates.Run
variable (u : g.Run d)
abbrev q (e : ℕ) := u.t - e*(g.n+2)
abbrev J (e : ℕ) (i : Fin g.m) (t : ℕ) := (u.normal i).coeff (u.q e + t)
abbrev D (_u : g.Run d) (σ : Bool) (i : Fin g.m) (t : ℕ) :=
  ∑ j ∈ g.others i, sc ((g.b j-g.b i)⁻¹) *
    (row d t (g.branch (!σ) j) - row d t (g.branch σ i))

theorem J_eq (e : ℕ) (i : Fin g.m) (t : ℕ) :
    u.J e i t = sc (weight i) * diag g d i (u.q e+t) := u.normal_coeff ..

theorem J_block (e : ℕ) (i : Fin g.m) (t : ℕ) : Block u.w (u.J e i t) := by
  rw [u.J_eq]
  exact (diag_block u _ _).scale _

theorem J_grade (e : ℕ) (i : Fin g.m) (t : ℕ) : HasCost d (u.q e+t) (u.J e i t) := by
  rw [u.J_eq]
  exact (diag_grade g d i _).scale _

end Candidates.Run

namespace Leading
variable (h : Leading u e β)
include h

theorem q_eq : u.q e + e*(g.n+2) = u.t := by
  let i : Fin g.m := ⟨0,by have := g.three; omega⟩
  have he : X^(e*(g.n+2)) ∣ u.F.eval (-u.A false i) :=
    ⟨_,h.expand false i⟩
  exact Nat.sub_add_cancel ((HighCol.at_dvd_iff (u.F_at false i) u.F_ne).mp he)

theorem order (σ : Bool) (i : Fin g.m) :
    HighCol.At (u.normal i * u.offProd e σ i) (u.q e) u.S := by
  have hh := u.F_at σ i
  rw [h.expand] at hh
  constructor
  · apply X_pow_dvd_iff.mpr
    intro j hj
    rw [← coeff_X_pow_mul _ (e*(g.n+2))]
    exact X_pow_dvd_iff.mp hh.dvd _ (by rw [← h.q_eq]; omega)
  rw [← coeff_X_pow_mul _ (e*(g.n+2)),h.q_eq,hh.coeff]

theorem raw (i : Fin g.m) :
    HighCol.At (u.normal i) (u.q e) (u.J e i 0) ∧
    u.J e i 0 * line u.w β ^ (g.n+2) = u.S := by
  have he := (h.order false i).cancel_right (by rw [h.prod_zero]; exact pow_ne_zero _ (line_ne u.w β))
  rw [h.prod_zero] at he
  exact he

theorem J_ne (i : Fin g.m) : u.J e i 0 ≠ 0 :=
  left_ne_zero_of_mul ((h.raw i).2.trans_ne u.F_ne)

theorem J_eq (i j : Fin g.m) : u.J e i 0 = u.J e j 0 :=
  mul_right_cancel₀ (pow_ne_zero _ (line_ne u.w β)) ((h.raw i).2.trans (h.raw j).2.symm)

theorem before (i : Fin g.m) (t : ℕ) (ht : t < u.q e) : diag g d i t = 0 := by
  have he := X_pow_dvd_iff.mp (h.raw i).1.dvd _ ht
  rw [u.normal_coeff] at he
  exact (mul_eq_zero.mp he).resolve_left (sc_ne (Candidates.Run.weight_ne i))

theorem J_range (i : Fin g.m) (ν : Exp) (hc : clean u.w ν) (he : (u.J e i 0).coeff ν ≠ 0) :
    0 < orig ν ∧ orig ν < u.w.a := by
  rw [u.J_eq,Nat.add_zero,MvPolynomial.coeff_C_mul] at he
  exact ⟨diag_pos (right_ne_zero_of_mul he),
    diag_lt u hc (right_ne_zero_of_mul he) (h.before i)⟩

theorem coefficient (σ : Bool) (i : Fin g.m) (j : ℕ) :
    (u.F.eval (-u.A σ i)).coeff (u.t+j) =
      (skipCost (u.q e) (u.normal i) * u.offProd e σ i).coeff j := by
  have hh := h.expand σ i
  rw [← skipCost_restore (h.raw i).1.dvd,mul_assoc (X^u.q e),← mul_assoc,← pow_add,
    Nat.add_comm _ (u.q e),h.q_eq] at hh
  rw [hh,Nat.add_comm u.t j,coeff_X_pow_mul]

theorem next_one (σ : Bool) (i : Fin g.m) :
    (u.F.eval (-u.A σ i)).coeff (u.t+1) =
      u.J e i 1 * line u.w β ^ (g.n+2) +
      u.J e i 0 * (line u.w β ^ (g.n+1) * u.D σ i (e+1)) := by
  rw [h.coefficient,mul_1,h.prod_zero,skipCost_coeff,skipCost_coeff,add_comm]
  have hr := product_next (j := 1) one_pos (.inl rfl) (h.off_zero σ i)
  rw [g.card_others] at hr
  simp only [u.off_coeff] at hr
  rw [Candidates.Run.offProd,hr]
  rfl

end Leading


end StanleyM3.Obstruction
