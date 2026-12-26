module
public import StanleyM3.Interpolation.Affine

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}
variable [CharZero F]
variable {p : (LaurentSeries F)[X]} {D B : Fin m → LaurentSeries F}

omit [CharZero F] in
/-- All divided differences have the same residue, even at coincident
nodes. -/
theorem common_residue (P : (PowerSeries F)[X]) {y z : PowerSeries F}
    (hy : red F y=0) (hz : red F z=0) :
    P.eval y - P.eval z = (y-z)*(sec z P).eval y ∧
      red F ((sec z P).eval y) = red F (P.coeff 1) := by
  constructor
  · have hh := congrArg (Polynomial.eval y) (sec_mul z P)
    simpa only [eval_mul,eval_sub,eval_X,eval_C] using hh.symm
  rw [← eval_map_apply,hy,← coeff_zero_eq_eval_zero,coeff_map,
    sec,coeff_divByMonic_X_sub_C_rec,map_add,map_mul,hz,zero_mul,add_zero]

variable {g : ℕ} {b : Fin m → PowerSeries F}

omit [CharZero F] in
theorem accelerate (h0 : ∀ i,red F (x i)=0)
    (hb : ∀ i, P.eval (x i) = t F^g*b i)
    (hmin : ¬∀ i j, (x i-x j)*t F ∣ t F^g*(b i-b j)) :
    red F (P.coeff 1) ≠ 0 ∧ ∀ i j, ∃ u : PowerSeries F,
      t F^g*(b i-b j)=(x i-x j)*u ∧ red F u=red F (P.coeff 1) := by
  have hp (i j : Fin m) := common_residue P (h0 i) (h0 j)
  simp only [hb,← mul_sub] at hp
  refine ⟨fun h => hmin (fun i j => ?_),fun i j => ⟨_,hp i j⟩⟩
  rw [(hp i j).1]
  exact mul_dvd_mul (dvd_refl _) (PowerSeries.X_dvd_iff.mpr ((hp i j).2.trans h))


/-- Recover the new mean interpolant after removing a known variation.
Both weighted rows and the combined variation are kept before reduction. -/
theorem direction (hx : Function.Injective x)
    (hH : H.map (red F) = C a) (ha : a ≠ 0)
    (hd : row (fun i => inc F (x i)) D = H.map (inc F))
    {D' : Fin m → LaurentSeries F} {A V : (PowerSeries F)[X]}
    (hd' : row (fun i => inc F (x i)) D' = A.map (inc F))
    (hv : variation (fun i => inc F (x i)) D (fun i => inc F (t F^g*b i)) +
      variation (fun i => inc F (x i)) D' (fun i => inc F (V.eval (x i))) = Q.map (inc F))
    (hm : 0<m) :
    ∃ P : (PowerSeries F)[X], P.natDegree < m ∧ ∀ i, P.eval (x i) = t F^g*b i := by
  have he : variation (fun i => inc F (x i)) D (fun i => inc F (t F^g*b i)) =
      (Q-action x A V).map (inc F) := by
    rw [Polynomial.map_sub,map_action,← hd',action_row _ _
      (fun i => inc F (V.eval (x i))) _ (fun i => eval_map_apply ..) hm,← hv,add_sub_cancel_right]
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨P,hP,hb⟩ := integral hx hH ha hd he ⟨i,_,rfl⟩
  exact ⟨P,hP,fun j => inc_injective (hb j)⟩


/-- In the paired case remove the two affine terms. It suffices to
test the residual row only up to and including its putative first weight. -/
theorem direction_tail (hH : H.map (red F) = C a) (ha : a ≠ 0)
    (hp : P.natDegree < m) (hm : 2 ≤ m)
    (hr : ∀ f, f<n → ∀ V, P-C (P.coeff 0)-C (P.coeff 1)*X=C (t F^f)*V →
      ∀ l, 1 ≤ l → t F ∣ (action x H V).coeff l) :
    ∀ l, 2 ≤ l → t F^n ∣ P.coeff l := by
  let L := P-C (P.coeff 0)-C (P.coeff 1)*X
  have hl : L.natDegree < m := by
    refine lt_of_le_of_lt (natDegree_sub_le ..) (max_lt ?_ ?_)
    · exact (natDegree_sub_le ..).trans_lt (max_lt hp (by rw [natDegree_C];omega))
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X];omega)
  have ht (f : ℕ) (hf : f ≤ n) : C (t F^f) ∣ L := by
    induction f with
    | zero => simp
    | succ f ih =>
      obtain ⟨V,hV⟩ := ih (by omega)
      have hne := pow_ne_zero f (t_nonzero (F:=F))
      have hd : V.natDegree < m := by rw [hV,natDegree_C_mul hne] at hl;exact hl
      have hz : (V.map (red F)).natDegree ≤ 1 := by
        apply degree_from_action (fun i => red F (x i)) ha (natDegree_map_le.trans_lt hd)
        intro l h
        rw [← hH,← map_action,coeff_map]
        exact PowerSeries.X_dvd_iff.mp (hr f hf V hV l h)
      have ho : V.map (red F)=0 := by
        ext i
        rw [coeff_zero]
        by_cases hi : 1 < i
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        have hh := congrArg (fun p : (PowerSeries F)[X] => p.coeff i) hV
        dsimp only [L] at hh
        rw [coeff_C_mul] at hh
        have he : V.coeff i = 0 := by
          apply (mul_eq_zero.mp _).resolve_left hne
          rw [← hh]
          interval_cases i <;> simp
        rw [coeff_map,he,map_zero]
      rw [hV,pow_succ,map_mul]
      exact mul_dvd_mul (dvd_refl _) ((red_zero V).mp ho)
  intro l h
  have hw := (C_dvd_iff_dvd_coeff _ _).mp (ht n le_rfl) l
  simpa only [L,coeff_sub,coeff_C,coeff_C_mul,coeff_X,ite_eq_right (by omega : l≠0),
    ite_eq_right (by omega : 1≠l),mul_zero,sub_zero] using hw

end StanleyM3.Interpolation
