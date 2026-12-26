module
public import StanleyM3.Pairing.Stable

/-! Polarization of the first layer. The scalar parameters have weight
zero, and the binomial coefficients count the orders of the commuting
directional derivatives. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {D E : Op} {c : ℕ → ℕ} {f g : RTree → R}

theorem Direction.scale_pow (hd : Direction a L c D) (ha : Low L A) (n : ℕ) (F : R) :
    ((A • D)^n) F = A^n * (D^n) F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,LinearMap.smul_apply,smul_eq_mul,hd.leibniz,
      hd.kill (ha.pow n),zero_mul,zero_add,pow_succ' A,pow_succ' D,mul_apply_eq_comp,mul_assoc]

theorem Direction.left_power (hd : Direction a L c D) (ha : Low L A) (n : ℕ) (F : R) :
    (D^n) (A*F) = A * (D^n) F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,hd.leibniz,hd.kill ha,zero_mul,zero_add,mul_apply_eq_comp]

def mixedPart (D E : Op) (n j : ℕ) (F : R) := (E^(n-j)) ((D^j) F)

def polar (D E : Op) (n i : ℕ) (F : R) (j : ℕ) :=
  (n.choose j : R) * layer (mixedPart D E n j F) i

def homogeneous (n : ℕ) (f : ℕ → R) (A B : R) :=
  ∑ j ∈ range (n+1), A^j * B^(n-j) * f j

def homPoly (n : ℕ) (f : ℕ → R) (P Q : R[X]) :=
  ∑ j ∈ range (n+1), P^j * Q^(n-j) * C (f j)

theorem homPoly_eval (n : ℕ) (f : ℕ → R) (P Q : R[X]) (z : R) :
    (homPoly n f P Q).eval z = homogeneous n f (P.eval z) (Q.eval z) := by
  simp only [homPoly,homogeneous,eval_finsetSum,eval_mul,eval_pow,eval_C]

theorem polar_eq (hd : Direction a L c D) (he : Direction a L c E)
    (ha : Low L A) (hb : Low L B) (ha' : Pure 0 A) (hb' : Pure 0 B) (F : R) (n i : ℕ) :
    layer (((A • D + B • E)^n) F) i = homogeneous n (polar D E n i F) A B := by
  rw [((hd.scale ha).commute (he.scale hb)).add_pow,LinearMap.sum_apply,layer_sum]
  apply sum_congr rfl
  intro j _
  rw [← nsmul_eq_mul',LinearMap.smul_apply,layer_smul,nsmul_eq_mul,mul_apply_eq_comp,
    he.scale_pow hb,hd.scale_pow ha,hd.left_power (hb.pow _),
    show (D^j) ((E^(n-j)) F) = mixedPart D E n j F from by
      rw [← mul_apply_eq_comp (D^j),((hd.commute he).pow_pow _ _).eq,
        mul_apply_eq_comp,mixedPart]]
  have hp := pure_pow ha' j
  have hq := pure_pow hb' (n-j)
  rw [zero_mul] at hp hq
  rw [layer_zero_mul hp,layer_zero_mul hq,polar]
  ring

theorem polar_part (a b n i : ℕ) (F : R) (j : ℕ) :
    polar (part a) (part b) n i F j =
    (n.choose j : R) * layer (mix a b j (n-j) F) i := by
  rw [polar,mixedPart,part_pow,part_pow,mix]

theorem polar_T (p : Pair a m s l h u u)
    (hd : Direction a L c D) (he : Direction a L c E)
    (hf : ∀ z ∈ l+h, D z.Q = f z) (hg : ∀ z ∈ l+h, E z.Q = g z)
    (x y : ℚ) (n i : ℕ) :
    homogeneous n (polar D E n i (bigDelta l h)) (scalar x) (scalar y) =
    (n.factorial:R) * T i n l h (fun z => scalar x * f z + scalar y * g z) := by
  rw [← polar_eq hd he (low_const _ _) (low_const _ _) (pure_scalar x) (pure_scalar y)]
  apply panel_factor p ((hd.scale (low_const _ _)).add (he.scale (low_const _ _)))
  intro z hz
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    hf z hz,hg z hz]

end StanleyM3.Pairing

