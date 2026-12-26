module
public import StanleyM3.M3.InjectRoot

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def cost (d : ℕ → ℕ) : R →ₐ[ℚ] R[X] :=
  MvPolynomial.aeval fun i => C (p i)*X^(d i)

theorem cost_p (d : ℕ → ℕ) (i : ℕ) : cost d (p i) = C (p i)*X^(d i) :=
  MvPolynomial.aeval_X _ _

theorem cost_graded (d : ℕ → ℕ) : Graded (cost d) := by
  intro i j
  rw [cost_p,coeff_C_mul_X_pow]
  split
  · exact wt_p _
  simp [Pure]

theorem cost_constant (d : ℕ → ℕ) (h : layer F 0 = 1) :
    layer ((cost d F).coeff 0) 0 = 1 := by
  rw [(cost_graded d).comm,h,map_one,coeff_one,ite_eq_left rfl]

theorem cost_at_mark (φ : R →ₐ[ℚ] R[X]) (a : ℕ) (F A : R) :
    ((mark a F).map φ.toRingHom).eval (φ A) = φ (subst a A F) := by
  rw [← mark_eval]
  exact eval_map_apply ..

theorem cost_full (φ : R →ₐ[ℚ] R[X]) (a : ℕ) (F : R) :
    ((mark a F).map φ.toRingHom).eval (φ (p a)) = φ F := by
  have e : subst a (p a) = AlgHom.id ℚ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change subst _ _ (p i) = p i
    by_cases hi : i = a
    · subst i;rw [subst_at]
    exact subst_ne _ hi
  rw [cost_at_mark,e];rfl

theorem dvd_eval {S : Type} [CommRing S] {f : S[X]} {b : S}
    (h : ∀ i, b ∣ f.coeff i) (z : S) : b ∣ f.eval z := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (h i) _)

theorem cancel_cost {f g : R[X]} (hg : g.coeff 0 ≠ 0) (hd : X^n ∣ f*g) : X^n ∣ f := by
  apply X_pow_dvd_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have e := X_pow_dvd_iff.mp hd i hi
    rw [poly_edge (fun j hj => ih j hj (by omega))] at e
    exact (mul_eq_zero.mp e).resolve_right hg

theorem multiset_cost {ι : Type} {f : ι → R} {t : Multiset ι} (d : ℕ → ℕ)
    (h : ∀ x ∈ t, X^k ∣ cost d (f x)) : X^(t.card*k) ∣ cost d (t.map f).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm,pow_add,Multiset.map_cons,
      Multiset.prod_cons,map_mul]
    exact mul_dvd_mul (h x (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem Pair.cost_delta (q : Pair a m s l h u v) (d : ℕ → ℕ)
    (hx : x ∈ l) (hcross : ∀ y ∈ h, X^k ∣ cost d (tailQ y - tailQ x)) :
    ∀ i, X^(m*k) ∣ (transformed a l h u v (cost d)).coeff i := by
  have hz : layer ((cost d (-tailQ x)).coeff 0) 0 ≠ 0 := by
    rw [map_neg,coeff_neg,layer,map_neg,coeff_neg,neg_ne_zero]
    exact (cost_constant d (F:=tailQ x) (by rw [tail_prefix (x:=x) rfl _ x.order_pos,P_zero])).trans_ne one_ne_zero
  apply q.eval_dvd (cost_graded d) hz
  rw [transformed,cost_at_mark,delta,map_sub,map_mul,true_root hx (q.left x hx),
    zero_mul,zero_sub,map_mul,other_product q.right,map_neg (cost d),map_mul (cost d),
    ← q.lenR]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (multiset_cost d (f:=fun y => tailQ y-tailQ x) hcross) _)

theorem Pair.cost_dvd (q : Pair a m s l h u u) (d : ℕ → ℕ) (_hd : d a=0)
    (hcross : ∀ x ∈ l, ∀ y ∈ h, X^k ∣ cost d (tailQ y - tailQ x)) :
    X^(m*k) ∣ cost d (forest l-forest h) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have he := dvd_eval (q.cost_delta d hx (hcross x hx)) (cost d (p a))
  rw [transformed,cost_full,delta,← sub_mul,map_mul] at he
  refine cancel_cost ?_ he
  intro hz
  have ht := cost_constant d (forest_bound u).2
  rw [hz] at ht
  simp [layer] at ht

end StanleyM3.M3
