module
public import StanleyM3.Obstruction.LinearLayers
public import StanleyM3.Path.Nest

/-! The quadratic rows do not involve either free mark. Mixed partial
derivatives extract their actual two-cut coefficients. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial RTree
open M3 (part cost Free tailQ)
open MvPolynomial (pderiv pderiv_mul pderiv_X_of_ne pderiv_X_self pderiv_comm)
variable {g : Candidates} {d : ℕ → ℕ} {i j a k t : ℕ} {x : RTree}

def row (d : ℕ → ℕ) (t : ℕ) (x : RTree) : R := part d t (tailQ x)

theorem row_no_x (d : ℕ → ℕ) (t : ℕ) (hx : x.order = a) :
    pderiv a (row d t x) = 0 := by
  rw [row,pd_part,tail_no_x hx]
  simp [part]

theorem mixed_high (hx : x.order = a) (hk : k < a) (hi : k < i) :
    pderiv i (pderiv (a-k) (tailQ x)) = 0 :=
  Connected.pderiv_of_degree ((M3.pd_bound (tail_bound hx) (a-k)).trans_lt (by omega))

theorem row_no_z (hd : Free a k d) (ht : d k < t) (hl : ∀ i < k, t < d i)
    (hx : x.order = a) : pderiv (a-k) (row d t x) = 0 := by
  apply ((cost_part d t (tailQ x)).derivative hd.z).zero (by omega)
  intro i hi
  rw [pd_part,hd.z,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  rcases lt_trichotomy i k with h|rfl|h
  · exact pd_part_zero (hl _ h) _
  · rw [pd_part,ite_eq_left ht.le,HighCol.mixed_on_tail hd.pos hd.half hx]
    have he (u v : ℕ) : (u:R) + v = sc ((u:ℚ)+v) := by simp [sc]
    rw [he,part_const_zero _ (by omega)]
  rw [pd_part,mixed_high hx (by have := hd.half; omega) h]
  simp [part]

theorem Candidates.no_z_final (hx : x.order = g.a) :
    pderiv g.z (row g.finalCost 2 x) = 0 := by
  apply row_no_z g.final_free (by rw [Candidates.finalCost,g.price_k]; decide) _ hx
  intro i hi
  have := g.kr
  have := g.rz
  have := g.za
  unfold finalCost Candidates.price
  split_ifs <;> omega

theorem Candidates.no_z_last (hx : x.order = g.a) :
    pderiv g.z (row g.lastCost 2 x) = 0 := by
  apply row_no_z g.last_free (by rw [Candidates.lastCost,g.price_k]; decide) _ hx
  intro i hi
  have := g.kr
  have := g.rz
  have := g.za
  unfold lastCost Candidates.price
  split_ifs <;> omega

theorem Candidates.no_z_probe (ht : t = 6 ∨ t = 7) (hx : x.order = g.a) :
    pderiv g.z (row g.probeCost t x) = 0 := by
  apply row_no_z g.probe_free (by rw [Candidates.probeCost,g.price_k]; omega) _ hx
  intro i hi
  have := g.kr
  have := g.rz
  have := g.za
  unfold probeCost Candidates.price
  split_ifs <;> omega

theorem row_second (hd : Free a k d) (hx : x.order = a) (he : d i + d j = t)
    (hi : i ≠ a) (hij : k < i+j) :
    pderiv j (pderiv i (row d t x)) = sc (Path.second x.Q i j) := by
  have h₀ : pderiv i (tailQ x) = pderiv i x.Q := by
    rw [tailQ,hx,map_sub,p,pderiv_X_of_ne (Ne.symm hi),sub_zero]
  have hh := hd.half
  rw [row,pd_part,ite_eq_left (by omega),h₀,pd_part_eq (show d j = t-d i by omega),
    hd.low ((M3.pd_bound (M3.pd_bound ((bounds x).1.trans_eq hx) i) j).trans_lt (by omega))]
  rfl

theorem row_pair (hd : Free a k d) (hx : x.order = a) (he : d i + d j = t)
    (hi : i ≠ a) (hij : k < i+j) (hne : i ≠ j) :
    pderiv j (pderiv i (row d t x)) = sc (Path.quadratic x i j) := by
  rw [row_second hd hx he hi hij,Path.second_coeff,ite_eq_right hne,mul_one,Path.quadratic]

theorem row_coeff_pair (d : ℕ → ℕ) (hx : x.order = a) (he : d i + d j = t)
    (hi : i ≠ a) :
    (row d t x).coeff (Finsupp.single i 1 + Finsupp.single j 1) = Path.quadratic x i j := by
  rw [row,part_extract _ _ _ _ (by rw [map_add,Finsupp.weight_single,
    Finsupp.weight_single,one_smul,one_smul,he]),tailQ,hx,AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply,MvPolynomial.coeff_X,ite_eq_right,sub_zero]
  · rfl
  intro h
  have h₁ := congrArg (fun f : Exp => f i) h
  simp only [Finsupp.single_eq_of_ne hi,Finsupp.add_apply,Finsupp.single_eq_same] at h₁
  omega

variable {F : R}

theorem HasCost.pd (hf : HasCost d t F) (i : ℕ) :
    HasCost d (t-d i) (pderiv i F) := by
  intro ν hv
  rw [MvPolynomial.coeff_pderiv] at hv
  have he := hf _ (left_ne_zero_of_mul hv)
  rw [map_add,Finsupp.weight_single,one_smul] at he
  omega

theorem HasCost.pd_zero (hf : HasCost d t F) (hi : t < d i) : pderiv i F = 0 := by
  by_contra hh
  obtain ⟨ν,hv⟩ := MvPolynomial.ne_zero_iff.mp hh
  rw [MvPolynomial.coeff_pderiv] at hv
  have he := hf _ (left_ne_zero_of_mul hv)
  rw [map_add,Finsupp.weight_single,one_smul] at he
  omega

theorem Candidates.final_loc {i : ℕ} (hi : 0 < g.finalCost i) (hi' : g.finalCost i ≤ 2) :
    i = g.k ∨ i = g.r := by
  unfold finalCost Candidates.price at *
  split_ifs at * <;> omega

theorem final_zero {F : R} (hf : HasCost g.finalCost 2 F)
    (hk : pderiv g.k (pderiv g.k F) = 0)
    (hr : pderiv g.r (pderiv g.r F) = 0)
    (hkr : pderiv g.r (pderiv g.k F) = 0) : F = 0 := by
  apply hf.zero (by decide)
  intro i hi
  by_cases h : g.finalCost i ≤ 2
  · have hi' := Candidates.final_loc hi h
    have h₁ : g.finalCost i = 1 := hi'.elim (fun h => h ▸ g.final_direction.k)
      (fun h => h ▸ g.final_direction.r)
    apply (hf.pd i).zero (by omega)
    intro j hj
    by_cases hh : g.finalCost j ≤ 2
    · rcases hi' with rfl|rfl <;> rcases Candidates.final_loc hj hh with rfl|rfl
      · exact hk
      · exact hkr
      · rw [pderiv_comm]; exact hkr
      exact hr
    exact (hf.pd i).pd_zero (by omega)
  exact hf.pd_zero (by omega)

def quadraticRow (g : Candidates) (x : RTree) : R :=
  sc (Path.quadratic x g.k g.k) * p g.k^2 +
  sc (Path.quadratic x g.k g.r) * (p g.k * p g.r) + sc (Path.quadratic x g.r g.r) * p g.r^2

theorem Candidates.quad_grade (g : Candidates) (x : RTree) :
    HasCost g.finalCost 2 (quadraticRow g x) := by
  have hk : HasCost g.finalCost 1 (p g.k) := g.final_direction.k ▸ cost_pure_var _ _
  have hr : HasCost g.finalCost 1 (p g.r) := g.final_direction.r ▸ cost_pure_var _ _
  rw [quadraticRow,sq,sq]
  exact (((hk.mul hk).scale _).add ((hk.mul hr).scale _)).add ((hr.mul hr).scale _)

theorem final_quad (hx : x.order = g.a) : row g.finalCost 2 x = quadraticRow g x := by
  have hk := g.final_direction.k
  have hr := g.final_direction.r
  have hp := g.nk
  have hkr := g.kr
  have ha := g.half
  have e₁ := row_second g.final_free hx (i := g.k) (j := g.k) (t := 2)
    (by omega) (by omega) (by omega)
  have e₂ := row_second g.final_free hx (i := g.r) (j := g.r) (t := 2)
    (by omega) (by omega) (by omega)
  have e₃ := row_pair g.final_free hx (i := g.k) (j := g.r) (t := 2)
    (by omega) (by omega) (by omega) (by omega)
  rw [Path.second_coeff,ite_eq_left rfl] at e₁ e₂
  unfold row at e₁ e₂ e₃
  apply sub_eq_zero.mp
  apply final_zero ((cost_part _ _ _).sub (g.quad_grade x))
  all_goals
    simp only [map_sub,e₁,e₂,e₃,quadraticRow,sq,pderiv_mul,map_add,scalar_pd,
      zero_mul,zero_add,p,pderiv_X_self,pderiv_X_of_ne g.kr.ne,
      pderiv_X_of_ne g.kr.ne.symm,mul_zero,mul_one,one_mul,add_zero]
    simp [Path.quadratic,sc,map_ofNat,one_add_one_eq_two]

end StanleyM3.Obstruction
