module
public import StanleyM3.Gamma.Precision

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f f' : RTree → R}

theorem panel_precision (g : Data a m s k l h u) (hd : ∀ i, price a L e i ≤ i)
    (hc : CostLow (price a L e) n (bigDelta l h)) (hf : Supports a L e (l+h) f) (i : ℕ) :
    Agree n (panel l h f i) 0 := by
  obtain ⟨D,hD,he⟩ := hf
  have ht := (hD.cost_pow hc i).original hd
  rw [pencil_difference g.toPair hD he] at ht
  exact remove_factorial ht

theorem shifted_agree (g : Data a m s k l h u) (hd : ∀ i, price a L e i ≤ i)
    (hc : CostLow (price a L e) n (bigDelta l h)) (hf : Supports a L e (l+h) f) :
    Agree n (product (shifted f) l) (product (shifted f) h) := by
  rw [← pencil_one,← pencil_one,← agree_sub,← eval_sub,eval_eq_sum_range]
  apply agree_sum_zero
  intro i _
  rw [one_pow,mul_one];exact panel_precision g hd hc hf i

theorem extra_agree (g : Data a m s k l h u) (hd : ∀ i, price a L e i ≤ i)
    (hc : CostLow (price a L e) n (bigDelta l h))
    (hf : Supports a L e (l+h) f) (hf' : Supports a L e (l+h) f') (i : ℕ) :
    Agree n ((linProd (shifted f) f' l).coeff i) ((linProd (shifted f) f' h).coeff i) := by
  apply agree_coeff
  intro z
  rw [lin_eval,lin_eval]
  simp only [shifted,add_assoc]
  exact shifted_agree g hd hc (hf.plus (hf'.scale (low_const L z)))

theorem shifted_newton (g : Data a m s k l h u)
    (hv : ∀ j ≤ n, j ≤ m → Agree d ((linProd f (fun _ => 1) l).coeff (m-j))
       ((linProd f (fun _ => 1) h).coeff (m-j))) :
    Agree d (bracket l h (fun x => f x ^ n)) 0 := by
  have he := newton_match (S:=Jet d) (jet d).toRingHom g.toPair (f:=f) (n:=n) (by
    intro j hj hm
    have hh := hv j hj hm
    rw [lin_sel _ _ (by rw [g.lenL];omega),lin_sel _ _ (by rw [g.lenR];omega),
      g.lenL,g.lenR,Nat.sub_sub_self hm] at hh
    exact jet_eq.mpr hh)
  rw [bracket,agree_sub,← jet_eq,map_multiset_sum,map_multiset_sum,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_pow]
  exact he

theorem shifted_powers (g : Data a m s k l h u) (hs : Stage a m s k L e l h u)
    (hc : CostLow (price a L e) w (bigDelta l h)) (hf : Supports a L e (l+h) f) (n : ℕ) :
    Agree w (bracket l h (fun x => shifted f x ^ n)) 0 := by
  apply shifted_newton g
  exact fun _ _ _ => extra_agree g hs.price_le hc hf (hs.constant (Pairing.low_degree (by simp))) _

end StanleyM3.Gamma
