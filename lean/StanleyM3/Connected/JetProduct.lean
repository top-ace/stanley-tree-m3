module
public import StanleyM3.Connected.ProductBounds

/-! Align the marked and unmarked orders along a row. A triple of leading
coefficients can then be multiplied by the ordinary product rules. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e k n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B : R} {f g t F G H : ℚ[X]}

theorem At.twice {P : Bi} (h : At P k f) : At (2*P) k (2*f) := by
  rw [two_mul,two_mul]
  exact h.add h

structure JetAt (r e k : ℕ) (A : R) (f g t : ℚ[X]) : Prop where
  base : At (xi A) k f
  dot : At (J r e 1 A) k g
  second : At (J r e 2 A) k t

theorem JetAt.mul (h : JetAt r e k A f g t) (b : JetAt r e n B F G H) :
    JetAt r e (k+n) (A*B) (f*F) (g*F+f*G) (t*F+2*(g*G)+f*H) := by
  constructor
  · rw [map_mul]; exact h.base.mul b.base
  · rw [J_one_mul]; exact (h.dot.mul b.base).add (h.base.mul b.dot)
  · rw [J_two_mul]
    exact ((h.second.mul b.base).add (h.dot.mul b.dot).twice).add (h.base.mul b.second)

theorem JetAt.neg (h : JetAt r e k A f g t) : JetAt r e k (-A) (-f) (-g) (-t) := by
  constructor
  · rw [map_neg]; exact h.base.neg
  · rw [map_neg]; exact h.dot.neg
  · rw [map_neg]; exact h.second.neg

theorem JetAt.one (r e : ℕ) : JetAt r e 0 1 1 0 0 := by
  constructor
  · exact ⟨by simp,by simp⟩
  · exact ⟨by simp,by simp [J_one]⟩
  · exact ⟨by simp,by simp [J_two]⟩

def Aligned (r e : ℕ) (x : RTree) (h : Multiset RTree) : Prop :=
  ∀ y ∈ h, X^(crossIndex x y) ∣ J r e 1 (crossVal x y)

def variation (r e : ℕ) (x y : RTree) :=
  (J r e 1 (crossVal x y)).coeff (crossIndex x y)

def rowMark (r e b : ℕ) (x : RTree) (h : Multiset RTree) :=
  (J r e b (crossProduct x h)).coeff (rowOrder x h)

theorem exists_aligned (r : ℕ) (x : RTree) (h : Multiset RTree) :
    ∃ e, Aligned r e x h := by
  refine ⟨rowOrder x h,?_⟩
  intro y hy
  rw [J_one]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  obtain ⟨b,he⟩ := Multiset.exists_cons_of_mem hy
  rw [rowOrder,he,Multiset.map_cons,Multiset.sum_cons]
  exact Nat.le_add_right ..

theorem Aligned.descend (ha : Aligned r (e+1) x h)
    (hz : ∀ y ∈ h, variation r (e+1) x y = 0) : Aligned r e x h := by
  intro y hy
  have h := dvd_step (ha y hy) (hz y hy)
  rw [J_one,pow_succ' (X:Bi) e,mul_assoc,← J_one r e] at h
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hh := X_pow_dvd_iff.mp h (i+1) (Nat.succ_lt_succ hi)
  rwa [coeff_X_mul] at hh

theorem jet_branch (q : Pair a m s l h u v) (hr : a < 2*r)
    (hx : x ∈ l) (ha : Aligned r e x h) (hy : y ∈ h) :
    JetAt r e (crossIndex x y) (crossVal x y) (crossFirst x y) (variation r e x y) 0 := by
  refine ⟨cross_at q hx hy,⟨ha y hy,rfl⟩,?_⟩
  rw [J_two_cross (q.left _ hx) (q.right _ hy) hr]
  exact ⟨dvd_zero _,coeff_zero _⟩

theorem jet_product (w : Direct a m s r l h u v) (hx : x ∈ l) (ha : Aligned r e x h)
    {b : Multiset RTree} (hb : ∀ z ∈ b, z ∈ h) :
    JetAt r e (rowOrder x b) (crossProduct x b)
      (rowProduct x b) (rowMark r e 1 x b) (rowMark r e 2 x b) ∧
    ProductBounds (a-r) b.card (rowDegree x b) (rowProduct x b)
      (rowMark r e 1 x b) (rowMark r e 2 x b)
      (∀ z ∈ b, variation r e x z = 0) := by
  induction b using Multiset.induction_on with
  | empty =>
    have h1 := JetAt.one r e
    have h0 := product_empty (a-r) (p := ∀ z ∈ (0 : Multiset RTree), variation r e x z = 0)
      (by simp)
    simp only [rowMark,crossProduct,rowOrder,rowDegree,rowProduct,Multiset.map_zero,
      Multiset.sum_zero,Multiset.prod_zero,Multiset.card_zero,h1.dot.value,h1.second.value]
    exact ⟨h1,h0⟩
  | cons z b ih =>
    have hz := hb z (by simp)
    obtain ⟨ht,hb'⟩ := ih (fun w hw => hb w (Multiset.mem_cons_of_mem hw))
    have hprod := (jet_branch w.pair w.sizes.2.2.1 hx ha hz).mul ht
    rw [zero_mul,zero_add] at hprod
    have hd := hb'.cons (f := crossFirst x z) (w := crossDegree x z)
      (cross_first w.pair hx hz).hit rfl (cross_size w.pair w.prepared hx hz).1
      (cross_dvd w.prepared hx hz) (g := variation r e x z)
      (J_one_cross_degree (w.pair.left x hx) (w.pair.right z hz) _)
    have hs : crossProduct x (z ::ₘ b) = crossVal x z * crossProduct x b := by
      simp [crossProduct]
    have ho : rowOrder x (z ::ₘ b) = crossIndex x z + rowOrder x b := by simp [rowOrder]
    have hp : rowProduct x (z ::ₘ b) = crossFirst x z * rowProduct x b := by simp [rowProduct]
    have hn : rowDegree x (z ::ₘ b) = crossDegree x z + rowDegree x b := by simp [rowDegree]
    simp only [rowMark,hs,ho,hp,hn,hprod.dot.value,hprod.second.value,
      Multiset.card_cons,Multiset.forall_mem_cons]
    exact ⟨hprod,hd⟩

end StanleyM3.Connected

