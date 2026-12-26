module
public import StanleyM3.Gamma.Mean

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f f' : RTree → R}

def response (l h : Multiset RTree) (f : RTree → R) (n : ℕ) :=
  layer (product (shifted f) l-product (shifted f) h) n

def Same (x y : Fin m → RTree) (f : RTree → R) := ∀ i, f (y i) = f (x i)

theorem same_product (p : Matching g x y) (hs : Same x y f) :
    product f l = product f h := by
  rw [product,product,list_prod p.left,list_prod p.right]
  exact prod_congr rfl fun i _ => (hs i).symm

theorem same_top (p : Matching g x y) (hs : Same x y f) (n : ℕ) :
    T n m l h f = 0 := by
  rw [T,panel_top g.toPair,same_product p hs,sub_self];simp [layer]

theorem two_terms (g : Data a m s k l h u) (hn : n<a)
    (hS : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f) :
    response l h f n = T n (m-1) l h f + T n m l h f := by
  rw [response,← pencil_one,← pencil_one,← eval_sub,eval_eq_sum_range' (Nat.lt_succ_of_le
    (pencil_deg g.toPair f)),layer_sum]
  simp only [one_pow,mul_one]
  apply sum_last_two (by have := g.three;omega)
  intro i hi
  have hv := Nat.mul_le_mul_right a hi
  rw [Nat.succ_mul] at hv
  exact hS.weight_low hf (by omega)

theorem response_scale (p : Matching g x y) (hn : n<a) (hs : Same x y f)
    (hS : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f) (z : ℚ) :
    response l h (fun i => scalar z*f i) n = scalar z^(m-1) * response l h f n := by
  have h₁ : Same x y (fun i => scalar z*f i) := fun i => congrArg (scalar z * ·) (hs i)
  rw [two_terms g hn hS (hf.scale (low_const _ _)),two_terms g hn hS hf,
    same_top p h₁,same_top p hs,add_zero,add_zero,T,T,panel,panel,
    Pairing.pencil,Pairing.pencil,Pairing.pencil,Pairing.pencil,coeff_sub,
    Pairing.lin_scale,Pairing.lin_scale,← mul_sub,layer_zero_mul
      (show Pure 0 (scalar z^(m-1)) from by simpa using pure_pow (pure_scalar z) (m-1)),coeff_sub]

theorem response_shift (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    (h₀ : layer A 0 = layer B 0) :
    layer (product (fun z => shifted f z+A) l-product (fun z => shifted f z+A) h) w =
    layer (product (fun z => shifted f z+B) l-product (fun z => shifted f z+B) h) w := by
  have he := Pairing.leading_eval (n:=w) (P:=linProd (shifted f) (fun _ => 1) l-
      linProd (shifted f) (fun _ => 1) h)
    (fun i => by rw [coeff_sub,agree_sub]; exact extra_agree g hs.price_le hc hf (hs.constant (Pairing.low_degree (by simp))) i) h₀
  simpa only [eval_sub,lin_eval,mul_one,product] using he

theorem response_perturb (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f)
    (h₁ : layer A 0 = 0) (he : ∀ z ∈ l+h, f' z=f z+A) :
    response l h f' w = response l h f w := by
  have hv (t : Multiset RTree) (ht : ∀ z ∈ t, z ∈ l+h) :
      product (shifted f') t = product (fun z => shifted f z+A) t :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun z hz => by
      rw [shifted,shifted,he _ (ht z hz),add_assoc])
  have hh := response_shift g hs hc hf (A:=A) (B:=0) (by rw [h₁];simp [layer])
  simp only [add_zero] at hh
  rw [response,hv l (fun _ h => by simp [h]),hv h (fun _ h => by simp [h]),hh]
  rfl

end StanleyM3.Gamma
