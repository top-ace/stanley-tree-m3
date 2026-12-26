module
public import StanleyM3.Many.Sampling

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}

def rayProd (A E B : Fin m → T) (w z v : T) : T[X] :=
  ∏ i, (C (A i) + X * C (w + z*E i + v*B i))

theorem eval_ray (A E B : Fin m → T) (w z v t : T) :
    (rayProd A E B w z v).eval t = pencil A E B (t*w) (t*z) (t*v) := by
  rw [rayProd,pencil,eval_prod]
  exact prod_congr rfl fun i _ => by rw [eval_add,eval_C,eval_mul,eval_X,eval_C];ring

theorem coeff_ray (A E B : Fin m → T) (w z v : T) :
    (rayProd A E B w z v).coeff m = pencil 0 E B w z v := by
  let F (i : Fin m) := C (A i) + X * C (w + z*E i + v*B i)
  have hv := coeff_prod_of_natDegree_le univ F 1 (fun i _ => by
    apply (natDegree_add_le ..).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_X,natDegree_C])))
  rw [card_univ,Fintype.card_fin,mul_one] at hv
  unfold rayProd pencil
  refine hv.trans (prod_congr rfl fun i _ => ?_)
  simp only [F,coeff_add,coeff_C,one_ne_zero,ite_false,ite_true,coeff_X_mul,Pi.zero_apply,add_zero,zero_add]

theorem vary {w' : T} (h : ∀ t, Van n (spread A A' E B B' t z v)) (hh : Van k (w-w')) :
    Van (n+k) (spread A A' E B B' w z v - spread A A' E B B' w' z v) := by
  let G (A B : Fin m → T) := ∏ i, (X + C (A i + z*E i + v*B i))
  have he (t : T) : (G A B - G A' B').eval t = spread A A' E B B' t z v := by
    simp only [G,spread,pencil,eval_sub,eval_prod,eval_add,eval_X,eval_C,add_assoc]
  rw [← he,← he]
  exact lipschitz (fun t => (he t).symm ▸ h t) hh

def High (n g : ℕ) (A A' E B B' : Fin m → T) : Prop :=
  ∀ w z v : T, Van n (spread A A' E B B' w (X*z) (X^(g+1)*v))

theorem High.top (h : High n g A A' E B B') (w z v : T) :
    Van n (spread 0 0 E B B' w (X*z) (X^(g+1)*v)) := by
  let F := rayProd A E B w (X*z) (X^(g+1)*v) - rayProd A' E B' w (X*z) (X^(g+1)*v)
  have hv : ∀ t, Van n (F.eval t) := by
    intro t
    rw [show F = _ from rfl,eval_sub,eval_ray,eval_ray,mul_left_comm t X,
      mul_left_comm t (X^(g+1))]
    exact h _ _ _
  simpa only [F,coeff_sub,coeff_ray,spread] using sampled hv m

theorem High.stable (h : High n g A A' E B B') {w w' z v : T} (hh : Van k (w-w')) :
    Van (n+k) (spread 0 0 E B B' w (X*z) (X^(g+1)*v) -
      spread 0 0 E B B' w' (X*z) (X^(g+1)*v)) := by
  let F (t : T) := rayProd A E B t (X*z) (X^(g+1)*v) - rayProd A' E B' t (X*z) (X^(g+1)*v)
  have hv : ∀ t, Van (n+k) ((F w-F w').eval t) := by
    intro t
    simp only [F,eval_sub,eval_ray,mul_left_comm t X,mul_left_comm t (X^(g+1))]
    exact vary (fun _ => h _ _ _) (by rw [← mul_sub]; exact hh.left _)
  simpa only [F,coeff_sub,coeff_ray,spread] using sampled hv m

end StanleyM3.Many
