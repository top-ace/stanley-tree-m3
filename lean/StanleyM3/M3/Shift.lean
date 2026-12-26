module
public import StanleyM3.M3.Recurrence

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT (cut)
open MvPolynomial (pderiv)

theorem avoids (hd : pderiv i F = 0) : i ∉ F.vars := by
  intro hh
  obtain ⟨w,hw,hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hh
  have he : Finsupp.single i 1 ≤ w := by
    intro j
    by_cases e : i = j
    · subst j
      rw [Finsupp.single_eq_same];exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    exact Nat.zero_le _
  have h := MvPolynomial.coeff_pderiv (i:=i) F (w-Finsupp.single i 1)
  rw [hd,AddMonoidAlgebra.coeff_zero,tsub_add_cancel_of_le he] at h
  have e := (mul_eq_zero.mp h.symm).resolve_left (MvPolynomial.mem_support_iff.mp hw)
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne' e

theorem cut_of_deriv (h : cut a F = F) (hd : ∀ i, r < i → pderiv i F = 0) :
    cut r F = F := by
  apply HFT.unchanged
  intro i hi
  have h₀ : i ≠ 0 := by
    rw [← h,cut,MvPolynomial.aeval_eq_bind₁] at hi
    obtain ⟨j,_,hj⟩ := MvPolynomial.mem_vars_bind₁ _ _ hi
    split at hj
    · rename_i h
      simp [p] at hj
      omega
    simp at hj
  have h₁ : i ≤ r := le_of_not_gt (fun e => avoids (hd i e) hi)
  simp [h₁,Nat.one_le_iff_ne_zero.mpr h₀]

theorem Prepared.diff (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    cut r (tailQ y-tailQ x) = tailQ y-tailQ x := by
  have ex := q.maximal x hx
  have ey := q.maximal y hy
  rw [tailQ,tailQ,ex,ey,sub_sub_sub_cancel_right]
  apply cut_of_deriv (a:=a)
  · have e (z : RTree) (hz : z.order = a) : cut a z.Q = z.Q := by
      rw [Q_eq,map_add,HFT.cut_P _ hz.le,U,HFT.cut_complete (HFT.cut_P _ hz.le) hz.le]
    rw [map_sub,e y ey,e x ex]
  intro i hi
  rw [map_sub,sub_eq_zero]
  by_cases hu : i ≤ a
  · have hh := hp.marked (a-i) (by omega) y hy x hx
    simpa [Nat.sub_sub_self hu] using hh
  rw [Connected.pderiv_of_degree ((bounds y).1.trans_lt (by omega)),
    Connected.pderiv_of_degree ((bounds x).1.trans_lt (by omega))]

theorem shift_product (hl : ∀ x ∈ l, x.order = a)
    (hs : ∀ x ∈ l, tailQ x = cut r (tailQ x)+A) :
    mark a (forest l) = ((mark a (forest l)).map (cut r).toRingHom).comp (X+C A) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons z l ih =>
    rw [forest_cons,map_mul,marked_Q (hl z (by simp)),Polynomial.map_mul,mul_comp]
    congr 1
    · rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comp,X_comp,C_comp,
        add_assoc,← map_add,add_comm A]
      exact congrArg (fun q : R => X + C q) (hs z (by simp))
    exact ih (fun y hy => hl y (by simp [hy])) (fun y hy => hs y (by simp [hy]))

theorem Prepared.shift (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) (_hr : r < a) :
    mark a (delta l h u v) =
      ((mark a (delta l h u v)).map (cut r).toRingHom).comp
        (X + C (tailQ x - cut r (tailQ x))) := by
  have ht (z) (hz : z ∈ l+h) : tailQ z = cut r (tailQ z)+(tailQ x-cut r (tailQ x)) := by
    have e := hp.diff q (Multiset.mem_add.mpr (.inl hx)) hz
    rw [map_sub] at e
    linear_combination -e
  have hu := forest_cut (show ∀ y ∈ u, y.order ≤ r from fun z hz => hp.small _ (by simp [hz]))
  have hv := forest_cut (show ∀ y ∈ v, y.order ≤ r from fun z hz => hp.small _ (by simp [hz]))
  rw [delta,map_sub,map_mul,map_mul,mark_low (HFT.forest_low q.smallL),
    mark_low (HFT.forest_low q.smallR),Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_C,sub_comp,mul_comp,mul_comp,C_comp,C_comp]
  have hu' : (cut r).toRingHom (forest u) = forest u := hu
  have hv' : (cut r).toRingHom (forest v) = forest v := hv
  rw [hu',hv',← shift_product q.left (fun z hz => ht z (by simp [hz])),
    ← shift_product q.right (fun z hz => ht z (by simp [hz]))]

end StanleyM3.M3
