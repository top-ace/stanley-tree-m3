module
public import StanleyM3.Gamma.ShiftPower

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

theorem affine_power (a b : R) {k n : ℕ} (hk : k ≤ n) :
    ((C a * X + C b)^n).coeff k = a^k * b^(n-k) * (n.choose k : R) := by
  have he (j : ℕ) :
      (C a * X)^j * C b^(n-j) * (n.choose j : R[X]) =
        C (a^j * b^(n-j) * (n.choose j : R)) * X^j := by
    rw [map_mul,map_mul,map_pow,map_pow,C_eq_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right (Ne.symm hj)

theorem bracket_apply {S T : Type*} [AddCommGroup S] [AddCommGroup T]
    {H : Type*} [FunLike H S T] [AddMonoidHomClass H S T] (m : H)
    (l h : Multiset RTree) (f : RTree → S) :
    m (bracket l h f) = bracket l h (fun x => m (f x)) := by
  rw [bracket,map_sub,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  rfl

theorem bracket_coeff (l h : Multiset RTree) (f : RTree → R[X]) (i : ℕ) :
    (bracket l h f).coeff i = bracket l h (fun x => (f x).coeff i) :=
  bracket_apply (Polynomial.lcoeff R i) _ _ _

theorem bracket_eval (l h : Multiset RTree) (f : RTree → R[X]) (B : R) :
    (bracket l h f).eval B = bracket l h (fun x => (f x).eval B) :=
  bracket_apply (evalRingHom B) _ _ _

theorem polar_power {f h₀ b : RTree → R}
    (hp : ∀ z : ℚ, Agree n (bracket l h (fun x => (b x + scalar z*f x)^(r+i)*h₀ x)) 0) :
    Agree n (bracket l h (fun x => f x^i * b x^r * h₀ x)) 0 := by
  let F := fun x => (C (f x)*X+C (b x))^(r+i)*C (h₀ x)
  have he : ∀ z, Agree n ((bracket l h F).eval (scalar z)) ((0:R[X]).eval (scalar z)) := by
    intro z
    rw [bracket_eval,eval_zero]
    simp only [F,eval_mul,eval_add,eval_C,eval_pow,eval_X,mul_comm _ (scalar z),add_comm _ (b _)]
    exact hp z
  have hh := agree_coeff he i
  rw [coeff_zero,bracket_coeff] at hh
  simp only [F,coeff_mul_C,affine_power _ _ (show i ≤ r+i by omega),Nat.add_sub_cancel] at hh
  have he' : ∀ x, f x ^ i * b x ^ r * ↑((r+i).choose i) * h₀ x =
      ((r+i).choose i) • (f x ^ i * b x ^ r * h₀ x) := by
    intro x; rw [nsmul_eq_mul];ring
  simp only [he',bracket,Multiset.sum_map_nsmul,← smul_sub] at hh
  apply Agree.cancel_smul (Nat.choose_pos (show i ≤ r+i by omega)).ne'
  rw [smul_zero];exact hh

theorem mixed_power {f b : RTree → R}
    (hp : ∀ z : ℚ, Agree n (bracket l h (fun x => (b x + scalar z*f x)^(r+i))) 0) :
    Agree n (bracket l h (fun x => f x^i * b x^r)) 0 := by
  simpa only [mul_one] using polar_power (r:=r) (i:=i) (f:=f) (b:=b) (h₀:=fun _ => 1)
    (l:=l) (h:=h) (n:=n) (by simpa only [mul_one] using hp)

end StanleyM3.Gamma
