module
public import StanleyM3.Gamma.ProductGain

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

def raisedRow (k j : ℕ) (z c : ℚ) (v : RTree) := strand k z v+scalar c*label j v

def gain (w j k : ℕ) := w+(j-k)

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem full : Access g j 0 w :=
  p.access (g.stage p.past.le p.half p.all_upper)

theorem later_label : Same x y (label j) :=
  fun i => p.pair_agree i j p.earlier_q

theorem more : gain w j k < a := by
  unfold gain
  have := p.clearance p.base
  have := p.short
  omega

theorem scaled_gain (z c : ℚ) :
    Agree (gain w j k) (product (raisedRow k j z c) l-product (raisedRow k j z c) h)
      (product (strand k z) l-product (strand k z) h) := by
  let B := fun i => scalar c * label j (x i)
  let U := strand k z ∘ x
  let V := strand k z ∘ y
  have hh (t) (ht : t ∈ l+h) : Agree k (strand k z t) 0 := by
    rw [strand_eq]
    exact (base_lead (by rw [g.maximal _ ht];have := g.short;omega) _).low
  have hd (i) (_ : i ∈ (univ : Finset (Fin m))) : Agree (q-k+k) (U i) (V i) := by
    rw [Nat.sub_add_cancel p.above.le]
    unfold U V
    simp only [Function.comp_apply,strand_eq,shifted]
    rw [p.standard _ i]
    exact (agree_sub.mp (p.diagQ _).1).symm.add (Agree.refl _ _)
  have hb (i) (_ : i ∈ (univ : Finset (Fin m))) : Agree (j-k+k) (B i) 0 := by
    rw [Nat.sub_add_cancel p.past.le]
    exact (weight_pure (show Pure j (label j (x i)) from layer_pure ..)).low.vanish_right _
  have he := gain_product (U:=U) (V:=V) (B':=B) (T':=univ)
    (fun i _ => hh _ (p.inL i)) (fun i _ => hh _ (p.inR i)) hd hb
  rw [card_univ,Fintype.card_fin,show m*k+(q-k)=w by
    have := p.order
    have ht : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
    have := p.above
    omega] at he
  rw [product,product,product,product,list_prod p.left,list_prod p.right,list_prod p.left,list_prod p.right]
  simp only [raisedRow,p.later_label _]
  exact he

def affineSlope (k j : ℕ) (z c : ℚ) (t : RTree) := baseSlope k (z-1) t + scalar c*label j t

theorem gainSupport (z c : ℚ) : Supports a j 0 (l+h) (affineSlope k j z c) := by
  let S := p.full.stage
  exact (((S.theta (.inl p.past)).scale (low_const _ _)).minus S.prefix_column).plus
    ((S.coordinate le_rfl (.inr rfl) p.all_upper).scale (low_const _ _))

theorem gainSame (z c : ℚ) : Same x y (affineSlope k j z c) := by
  intro i
  rw [affineSlope,affineSlope,p.standard _ i,p.later_label i]

theorem normalized_gain (z c s' : ℚ) (h' : s' ≠ 1) (hi : i < gain w j k) :
    layer (product (fun t => raisedRow k j z c t+scalar s'*initial g.base.P k) l -
      product (fun t => raisedRow k j z c t+scalar s'*initial g.base.P k) h) i =
    scalar (1-s')^(m-1)* layer
      (product (raisedRow k j ((z-1)/(1-s')+1) (c/(1-s'))) l -
       product (raisedRow k j ((z-1)/(1-s')+1) (c/(1-s'))) h) i := by
  let A := (z-1)/(1-s')+1
  let B := c/(1-s')
  have hv (v : ℚ) : scalar (1-s')*scalar (v/(1-s')) = scalar v := by
    rw [← map_mul,mul_div_cancel₀ v (sub_ne_zero.mpr h'.symm)]
  have he (t) (ht : t ∈ l+h) :
      raisedRow k j z c t+scalar s'*initial g.base.P k =
      shifted (fun t => scalar (1-s') * affineSlope k j A B t) t := by
    change _ = t.Q + scalar (1-s') * affineSlope k j A B t
    rw [raisedRow,strand_eq,shifted,baseSlope,affineSlope,baseSlope,show A-1=(z-1)/(1-s') by
      unfold A;ring,initial_common g.toGamma ht (show g.base ∈ l+h by simp [g.mem])]
    unfold B
    rw [mul_add (scalar (1-s')),mul_sub (scalar (1-s')),← mul_assoc (scalar (1-s')),
      hv,← mul_assoc (scalar (1-s')) (scalar _),hv,
      show scalar (1-s')=1-scalar s' by simp [scalar]]
    ring
  have h₁ (v : Multiset RTree) (hh : ∀ t ∈ v, t ∈ l+h) :
      product (fun t => raisedRow k j z c t+scalar s'*initial g.base.P k) v =
      product (shifted (fun t => scalar (1-s') * affineSlope k j A B t)) v :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun t ht => he _ (hh _ ht))
  rw [h₁ l (fun _ hx => by simp [hx]),h₁ h (fun _ hx => by simp [hx])]
  have hs : shifted (affineSlope k j A B) = raisedRow k j A B := by
    funext t; rw [raisedRow,strand_eq,shifted,shifted,affineSlope,add_assoc]
  have hx := response_scale p.toMatching (hi.trans p.more) (p.gainSame A B)
    p.full.stage (p.gainSupport A B) (1-s')
  rw [response,response,hs] at hx
  exact hx

theorem translated_gain (z c t : ℚ) (ht : t ≠ 1) :
    Agree (gain w j k)
      (product (fun v => raisedRow k j z c v+scalar t*initial g.base.P k) l -
        product (fun v => raisedRow k j z c v+scalar t*initial g.base.P k) h)
      (product (fun v => strand k z v+scalar t*initial g.base.P k) l -
        product (fun v => strand k z v+scalar t*initial g.base.P k) h) := by
  have he (z) : raisedRow k j z 0=strand k z := by funext v;simp [raisedRow,scalar]
  intro i hi
  rw [p.normalized_gain z c t ht hi,p.scaled_gain _ _ i hi,← he z,
    p.normalized_gain z 0 t ht hi,zero_div,he]

theorem translated_low (z t : ℚ) :
    Agree w (product (fun v => strand k z v+scalar t*initial g.base.P k) l)
      (product (fun v => strand k z v+scalar t*initial g.base.P k) h) := by
  have ht := g.basic.constant ((low_const k t).mul (initial_low g.base.P (show k ≤ k+1 by omega)))
  have he := shifted_agree g g.basic.price_le p.base_cost ((g.base_support (z-1)).plus ht)
  simp only [strand_eq,shifted,add_assoc] at he ⊢
  exact he

end Gate

end StanleyM3.Gamma
