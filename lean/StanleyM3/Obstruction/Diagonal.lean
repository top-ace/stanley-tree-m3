module
public import StanleyM3.Obstruction.QuadraticLayers

/-! Paired diagonal differences have no x, are at most linear in z,
and their z terms have no P or U. The estimates apply at every cost. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (tailQ cost part)
open MvPolynomial (pderiv pderiv_mul)
variable {g : Candidates} {d : ℕ → ℕ} {t k : ℕ} {w : Window} {ν : Exp}
variable {F G : R} {a : ℚ} {i : Fin g.m}

theorem Block.sub (hF : Block w F) (hG : Block w G) : Block w (F-G) := by
  have hor (μ : Exp) (he : (F-G).coeff μ ≠ 0) : F.coeff μ ≠ 0 ∨ G.coeff μ ≠ 0 := by
    by_contra! hn
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hn.1,hn.2,sub_zero] at he
    exact he rfl
  refine ⟨hF.bound.sub hG.bound,?_,?_⟩
  · exact fun μ he => (hor μ he).elim (hF.noX _) (hG.noX _)
  exact fun μ hm he => (hor _ he).elim (hF.onlyLow μ hm) (hG.onlyLow μ hm)

theorem Block.scale (hF : Block w F) (a : ℚ) : Block w (sc a * F) := by
  have hh (μ : Exp) (he : (sc a*F).coeff μ ≠ 0) : F.coeff μ ≠ 0 := by
    rw [MvPolynomial.coeff_C_mul] at he
    exact right_ne_zero_of_mul he
  exact ⟨fun μ h => hF.bound _ (hh μ h),fun μ h => hF.noX _ (hh μ h),
    fun μ hm h => hF.onlyLow μ hm (hh _ h)⟩

theorem block_of_derivatives (hf : (wt F).natDegree ≤ w.a) (hx : pderiv w.a F = 0)
    (hk : pderiv w.k (pderiv (w.a-w.k) F) = 0)
    (hr : pderiv w.r (pderiv (w.a-w.k) F) = 0) : Block w F := by
  refine ⟨markBound_single hf,fun _ => no_var_coeff hx,?_⟩
  intro μ hm he
  have hh : (pderiv (w.a-w.k) F).coeff μ ≠ 0 := by
    rw [MvPolynomial.coeff_pderiv,hm.2,Nat.cast_zero,zero_add,mul_one]
    exact he
  have hu := coeff_weight_le hf he
  rw [map_add,orig_single,Nat.mul_one] at hu
  exact ⟨⟨no_var_coeff hk hh,no_var_coeff hr hh⟩,by have := w.half; omega⟩

def diag (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) : R :=
  row d t (g.y i) - row d t (g.x i)

theorem diag_part (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    diag g d i t = part d t (tailQ (g.y i)-tailQ (g.x i)) := (M3.subcost _ _ _).symm

theorem diag_grade (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    HasCost d t (diag g d i t) := by rw [diag_part]; exact cost_part _ _ _

theorem diag_bound (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    (wt (diag g d i t)).natDegree ≤ g.a := by
  rw [diag_part]
  apply M3.part_upper
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le (tail_bound (g.right_size i)) (tail_bound (g.left_size i)))

theorem diag_mixed (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    pderiv g.k (pderiv g.z (diag g d i t)) = 0 := by
  have hk : Path.number (g.y i) g.k = Path.number (g.x i) g.k := g.paired.same i
  have hz : Path.number (g.y i) (g.a-g.k) = Path.number (g.x i) (g.a-g.k) :=
    g.limits.complement _ (g.right i) _ (g.left i)
  rw [diag_part,pd_part]
  split
  · rw [pd_part,map_sub,map_sub,HighCol.mixed_on_tail g.nk g.khalf (g.right_size i),
      HighCol.mixed_on_tail g.nk g.khalf (g.left_size i),hk,hz,sub_self]
    simp [part]
  exact map_zero _

theorem diag_above (g : Candidates) (d : ℕ → ℕ) (i : Fin g.m) (t : ℕ) :
    pderiv g.r (pderiv g.z (diag g d i t)) = 0 := by
  have hk := g.khalf
  rw [diag_part,pd_part]
  split
  · rw [pd_part,map_sub,map_sub,mixed_high (g.right_size i) (by omega) g.kr,
      mixed_high (g.left_size i) (by omega) g.kr,sub_zero]
    simp [part]
  exact map_zero _

theorem diag_block (u : g.Run d) (i : Fin g.m) (t : ℕ) :
    Block u.w (diag g d i t) := by
  refine block_of_derivatives (diag_bound g d i t) ?_ (diag_mixed g d i t) (diag_above g d i t)
  change pderiv g.a _ = _
  rw [diag,map_sub,row_no_x _ _ (g.right_size i),row_no_x _ _ (g.left_size i),sub_zero]

theorem diag_pos (he : (diag g d i t).coeff ν ≠ 0) : 0 < orig ν := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h₀ : layer (diag g d i t) 0 = 0 := by
    rw [diag_part,part, (M3.cost_graded d).comm]
    have hh : layer (tailQ (g.y i) - tailQ (g.x i)) 0 = 0 := by
      have h₁ := g.left_size i
      have h₂ := g.right_size i
      rw [Path.layer_sub,M3.tail_prefix h₂ _ g.cmp.pos,M3.tail_prefix h₁ _ g.cmp.pos,P_zero,P_zero,sub_self]
    rw [hh,map_zero,coeff_zero]
  have hv := layer_coeff (diag g d i t) 0 ν
  rw [h₀,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,ite_eq_left hz] at hv
  exact he hv.symm

theorem complete_at_first (w : Window) (hd : M3.Free w.a w.k d)
    (hν : clean w ν) (F : R)
    (hf : ∀ i < w.a, ∀ j < t, part d j (layer F i) = 0) :
    (part d t (complete w.a F)).coeff ν = 0 := by
  rw [complete,part,map_sum,finsetSum_coeff,MvPolynomial.coeff_sum]
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [mul_comm,Pairing.cost_mul_p]
  split
  · rename_i h
    by_cases hx : w.a-i = w.a
    · rw [hx,MvPolynomial.coeff_mul_X',ite_eq_right (by simp [Finsupp.mem_support_iff,hν.1])]
    by_cases hz : w.a-i = w.a-w.k
    · rw [hz,MvPolynomial.coeff_mul_X',ite_eq_right (by simp [Finsupp.mem_support_iff,hν.2])]
    have he := hd.other _ hx hz
    have hz' := hf i hi' (t-d (w.a-i)) (by omega)
    rw [part] at hz'
    rw [hz',zero_mul]
    rfl
  rfl

theorem diag_before (g : Candidates) (i : Fin g.m) {s : ℕ} (hs : s < g.a) :
    layer ((g.y i).P-(g.x i).P) s = layer (tailQ (g.y i)-tailQ (g.x i)) s := by
  rw [Path.layer_sub,Path.layer_sub,M3.tail_prefix (g.right_size i) _ hs,
    M3.tail_prefix (g.left_size i) _ hs]

theorem diag_last (g : Candidates) (i : Fin g.m) :
    layer (tailQ (g.y i)-tailQ (g.x i)) g.a = complete g.a ((g.y i).P-(g.x i).P) := by
  have hy := Connected.layer_Q_top (g.y i)
  have hx := Connected.layer_Q_top (g.x i)
  rw [U,g.right_size] at hy
  rw [U,g.left_size] at hx
  rw [tailQ,tailQ,g.right_size,g.left_size,sub_sub_sub_cancel_right,
    Path.layer_sub,hy,hx]
  simp only [complete,Path.layer_sub,mul_sub,sum_sub_distrib]

/-- A top-weight term without either free variable would have to complete
a lower-cost term in the omitted difference. -/
theorem diag_lt (u : g.Run d) (hν : clean u.w ν) (he : (diag g d i t).coeff ν ≠ 0)
    (h₀ : ∀ j < t, diag g d i j = 0) : orig ν < g.a := by
  refine lt_of_le_of_ne (coeff_weight_le (diag_bound ..) he) ?_
  intro heq
  have hh := layer_coeff (diag g d i t) g.a ν
  rw [ite_eq_left heq,diag_part,part,(M3.cost_graded d).comm,diag_last] at hh
  have hz : (part d t (complete g.a ((g.y i).P-(g.x i).P))).coeff ν = 0 := by
    refine complete_at_first u.w u.book.free hν _ ?_
    intro a ha j hj
    rw [diag_before g i ha,part,← (M3.cost_graded d).comm]
    have he' := h₀ j hj
    rw [diag_part,part] at he'
    rw [he']
    simp [layer]
  rw [diag_part] at he
  exact he (hh.symm.trans hz)

end StanleyM3.Obstruction
