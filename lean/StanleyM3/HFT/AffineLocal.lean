module
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace StanleyM3.HFT

/-- A group acting through affine maps. The parametrization need not be faithful. -/
structure Affine (G : Type) [Group G] (m : ℕ) where
  a : G →* (ZMod m)ˣ
  b : G → ZMod m
  mul : ∀ g h, b (g*h) = (a g : ZMod m)*b h + b g

namespace Affine
variable {G : Type} [Group G] {m n p e : ℕ}

def act (A : Affine G m) (g : G) (x : ZMod m) := (A.a g : ZMod m)*x + A.b g

theorem act_mul (A : Affine G m) (g h : G) (x : ZMod m) :
    A.act (g*h) x = A.act g (A.act h x) := by
  simp only [act,map_mul,Units.val_mul,A.mul]; ring

theorem act_one (A : Affine G m) (x : ZMod m) : A.act 1 x = x := by
  have h := A.mul 1 1
  simp only [one_mul,map_one,Units.val_one] at h
  have h0 : A.b 1 = 0 := by simpa using (add_left_cancel (h.symm.trans (add_zero _).symm))
  simp [act,h0]

theorem act_injective (A : Affine G m) (g : G) : Function.Injective (A.act g) := by
  intro x y h
  have e := congrArg (A.act g⁻¹) h
  rwa [← act_mul,← act_mul,inv_mul_cancel,act_one,act_one] at e

def reduce (A : Affine G m) (h : n ∣ m) : Affine G n where
  a := (Units.map (ZMod.castHom h (ZMod n)).toMonoidHom).comp A.a
  b g := ZMod.castHom h (ZMod n) (A.b g)
  mul g k := by rw [A.mul,map_add,map_mul]; rfl

theorem reduce_act (A : Affine G m) (h : n ∣ m) (g : G) (x : ZMod m) :
    ZMod.castHom h (ZMod n) (A.act g x) = (A.reduce h).act g (ZMod.castHom h (ZMod n) x) := by
  rw [act,map_add,map_mul]; rfl

theorem reduce_a (A : Affine G m) (h : n ∣ m) (g : G) :
    ((A.reduce h).a g : ZMod n) = ZMod.castHom h (ZMod n) (A.a g : ZMod m) := rfl

theorem fixes_pow (A : Affine G n) (g : G) (hg : A.a g = 1) (x : ZMod n) :
    A.act (g^n) x = x := by
  have e : ∀ k : ℕ, A.act (g^k) x = x + (k : ZMod n)*A.b g := by
    intro k
    induction k with
    | zero => simp [act_one]
    | succ k ih =>
      rw [pow_succ',act_mul,ih,act,hg,Nat.cast_succ,Units.val_one]
      ring
  rw [e,ZMod.natCast_self,zero_mul,add_zero]

/-- An elementary chain-ring argument via the integer Bézout identity. -/
theorem dvd_of_gcd [NeZero m] (x y : ZMod m) (h : Nat.gcd x.val m ∣ y.val) : x ∣ y := by
  have hx : x ∣ ((Nat.gcd x.val m : ℕ) : ZMod m) := by
    have e := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab x.val m)
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_mul,add_zero] at e
    exact ⟨_,e⟩
  exact hx.trans (by simpa using (Nat.cast_dvd_cast (α := ZMod m) h))

theorem comparable (hp : p.Prime) (x y : ZMod (p^e)) : x ∣ y ∨ y ∣ x := by
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right x.val (p^e))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right y.val (p^e))
  rcases le_total i j with h|h
  · left; apply dvd_of_gcd
    apply dvd_trans _ (Nat.gcd_dvd_left y.val (p^e))
    rw [hi,hj]; exact pow_dvd_pow _ h
  · right; apply dvd_of_gcd
    apply dvd_trans _ (Nat.gcd_dvd_left x.val (p^e))
    rw [hi,hj]; exact pow_dvd_pow _ h

/-- Choose either 0 or 1. The displacement there divides the linear
coefficient minus one. Hence agreement of two powers forces agreement
of their multipliers, even if the action contains translations. -/
theorem local_orbit (hp : p.Prime) (A : Affine G (p^e)) (g : G) :
    ∃ x, Function.Injective (fun i : Fin (orderOf (A.a g)) => A.act (g^i.val) x) := by
  have hex : ∃ x, A.act g x - x ∣ (A.a g : ZMod (p^e)) - 1 := by
    rcases comparable hp (A.act g 0 - 0) (A.act g 1 - 1) with h|h
    · exact ⟨0,by convert dvd_sub h (dvd_refl _) using 1; unfold act; ring⟩
    · exact ⟨1,by convert dvd_sub (dvd_refl _) h using 1; unfold act; ring⟩
  obtain ⟨x,c,hc⟩ := hex
  have h : ∀ n : ℕ, ((A.a g : ZMod (p^e))^n) - 1 = (A.act (g^n) x - x)*c := by
    intro n
    induction n with
    | zero => simp [act_one]
    | succ n ih =>
      rw [pow_succ',pow_succ',act_mul,act]
      unfold act at hc
      linear_combination (A.a g : ZMod (p^e))*ih + hc
  refine ⟨x,?_⟩
  intro i j he
  dsimp only at he
  have h1 := h i.val
  rw [he, ← h j.val] at h1
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := A.a g) i.isLt j.isLt
  exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using sub_left_inj.mp h1)

end Affine
end StanleyM3.HFT
