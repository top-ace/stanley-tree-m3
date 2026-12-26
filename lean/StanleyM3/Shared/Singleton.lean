module
public import StanleyM3.Shared.Projected

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

theorem Initial.single_match (w : Initial g φ z n j) :
    ∃ x ∈ l, ∃ y ∈ h, φ (g.beta x) = φ (g.beta y) ∧ X^n ∣ atom φ y-atom φ x := by
  obtain ⟨b,hb,he⟩ := w.singleton
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp he
  obtain ⟨y,hy⟩ := Multiset.card_eq_one.mp ((g.size_eq φ b).symm.trans he)
  have hx' : x ∈ g.partL φ b := by rw [hx];simp
  have hy' : y ∈ g.partR φ b := by rw [hy];simp
  refine ⟨x,(group_mem.mp hx').1,y,(group_mem.mp hy').1,
    (group_mem.mp hx').2.trans (group_mem.mp hy').2.symm,?_⟩
  have hv := bundle_test _ hx' (w.low b hb)
  rw [hy,Multiset.map_singleton,Multiset.prod_singleton] at hv
  exact hv

theorem pow_prod {S : Type} [CommRing S] {P : S} {f : RTree → S}
    (hv : ∀ x ∈ l, P^k ∣ f x) : P^(l.card*k) ∣ (l.map f).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Nat.succ_mul,add_comm,pow_add]
    exact mul_dvd_mul (hv _ (by simp)) (ih fun y hy => hv _ (by simp [hy]))

def sol (φ : Z →+* K) (a k : ℕ) (x : RTree) :=
  incline (atom φ x) (colB (extend φ) a k x)

theorem raw_root (φ : Z →+* K) (hx : x ∈ l) (a k : ℕ) :
    atLine (-sol φ a k x) (raw (extend φ) a k l h) =
    -(h.map fun y => sol φ a k y - sol φ a k x).prod := by
  have he : readout (extend φ) ∘ Q = atom φ := funext (extend_Q φ)
  rw [raw,map_sub,atLine_plane,atLine_plane,he,Multiset.prod_eq_zero
    (Multiset.mem_map.mpr ⟨x,hx,add_neg_cancel _⟩),zero_sub]
  simp only [sol,colB,sub_eq_add_neg]

theorem root_constant (φ : Z →+* K) (a k : ℕ) (x : RTree) :
    ((-sol φ a k x).coeff 0).coeff 0 ≠ 0 := by
  rw [sol,coeff_neg,incline_zero,coeff_neg,coeff_add,coeff_C_zero,atom_unit,coeff_X_mul_zero,
    add_zero]
  exact neg_ne_zero.mpr one_ne_zero

theorem Initial.raw_low (w : Initial g φ z n j) :
    X^(n+(m-1)*k) ∣ raw (extend φ) a k l h := by
  obtain ⟨x,hx,y,hy,he,hd⟩ := w.single_match
  have hl : x ∈ l+h := by simp [hx]
  have low (z) (hz : z ∈ h) : X^k ∣ sol φ a k z-sol φ a k x := by
    rw [sol,sol,incline_sub,colB_diff g φ (by simp [hz]) hl]
    have ha := g.short
    refine incline_dvd (atom_low φ (g.right _ hz) (g.left _ hx) (by omega)
      (fun i hi => g.failure.prefix i hi z (by simp [hz]) x hl)) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have high : X^n ∣ sol φ a k y-sol φ a k x := by
    rw [sol,sol,incline_sub,colB_diff g φ (by simp [hy]) hl,he,sub_self,map_zero,mul_zero]
    exact incline_dvd hd (dvd_zero _)
  apply atLine_injective (root_constant φ a k x) (fun i _ => raw_thin _ g.toGamma i)
  rw [raw_root φ hx]
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hy
  have hm : t.card = m-1 := by
    have hh := g.lenR
    rw [ht,Multiset.card_cons] at hh
    omega
  have hv := pow_prod (l:=t) (fun z hz => low z (by rw [ht];simp [hz]))
  rw [hm] at hv
  rw [ht,Multiset.map_cons,Multiset.prod_cons,pow_add]
  exact dvd_neg.mpr (mul_dvd_mul high hv)

end StanleyM3.Shared
