module
public import StanleyM3.HFT.Totient
@[expose] public section
namespace StanleyM3.HFT
open Nat

/-- All five triples, with the open j ranges written without division. -/
def Direction (M D k p j : ℕ) : Prop :=
  (M = 6 ∧ D = 2 ∧ k = 2 ∧ 2*p < j ∧ j < 3*p) ∨
  (M = 8 ∧ D = 2 ∧ (k = 2 ∨ k = 3) ∧ 2*p < j ∧ k*j < 8*p) ∨
  (M = 24 ∧ D = 4 ∧ (k = 4 ∨ k = 5) ∧ 4*p < j ∧ k*j < 24*p)

theorem phi_cases {M D q : ℕ} (hM : 1 < M) (hq : 0 < q) (hd : q*D^2 < M)
    (horbit : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D) :
    M = 2 ∨ q = 1 ∧ ((M = 6 ∧ D = 2) ∨ (M = 8 ∧ D = 2) ∨ (M = 24 ∧ D = 4)) := by
  have h : D^2 < M := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (D^2) hq) hd
  have hs : M.totient ^ 2 < M ∨ 8 ∣ M ∧ M.totient ^ 2 < 4*M := by
    rcases horbit with ho|⟨he,ho⟩
    · exact .inl (lt_of_le_of_lt (Nat.pow_le_pow_left ho 2) h)
    · have := Nat.pow_le_pow_left ho 2
      exact .inr ⟨he,by nlinarith⟩
  rcases phi_screen hM hs with h2|rfl|rfl|rfl
  · exact .inl h2
  · rw [phi6] at horbit
    have hl : 2 ≤ D := by omega
    have he : D = 2 := by nlinarith
    subst D; norm_num at hd; omega
  · rw [phi8] at horbit
    have hl : 2 ≤ D := by omega
    have he : D = 2 := by nlinarith
    subst D; norm_num at hd; omega
  · rw [phi24] at horbit
    have hl : 4 ≤ D := by omega
    have he : D = 4 := by nlinarith
    subst D; norm_num at hd; omega

/-- Arithmetic part of the direction lemma. The input on φ is the orbit
lower bound combined with the degree upper bound for each direction. -/
theorem directions {r j k p q M D : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hj : 2*j < r) (hk : k*j < r)
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p))
    (horbit : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j := by
  let g := Nat.gcd r p
  have eg : M*g = r := by rw [hM]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left r p)
  have gp : g ∣ p := Nat.gcd_dvd_right _ _
  have gle := Nat.le_of_dvd hp gp
  have hpos : 0 < M := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eg; omega)
  have hφ := totient_pos.mpr hpos
  have pos : 0 < D := by omega
  have h1 : D*q ≤ k := (Nat.le_div_iff_mul_le hq).mp (hD.le.trans (min_le_left _ _))
  have h2 : D*p ≤ j-1 := (Nat.le_div_iff_mul_le hp).mp (hD.le.trans (min_le_right _ _))
  have dp : D*p < j := by have := Nat.mul_pos pos hp; omega
  have dq : D ≤ k := le_trans (by simpa using Nat.mul_le_mul_left D hq) h1
  have hd : q*D^2*p < r := calc
    _ = (D*q)*(D*p) := by ring
    _ ≤ k*j := Nat.mul_le_mul h1 dp.le
    _ < _ := hk
  have hlt : q*D^2 < M :=
    Nat.lt_of_mul_lt_mul_right (hd.trans_le (eg.ge.trans (Nat.mul_le_mul_left M gle)))
  have hM1 : 1 < M := lt_of_le_of_lt (Nat.mul_pos hq (pow_pos pos _)) hlt
  rcases phi_cases hM1 hq hlt horbit with h|⟨rfl,cases⟩
  · rw [h] at eg
    have := Nat.mul_le_mul_right p pos
    omega
  have hbound : M ≤ 2*D^2 := by
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have ep : g = p := by
    by_contra hn
    have h2g : 2*g ≤ p := by
      obtain ⟨a,e⟩ := gp
      have ha : 2 ≤ a := by
        by_contra! h
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl|rfl <;> simp at e <;> omega
      rw [e, mul_comm]
      exact Nat.mul_le_mul_left g ha
    rw [one_mul] at hd
    have : r ≤ D^2*p := calc
      r = M*g := eg.symm
      _ ≤ 2*D^2*g := Nat.mul_le_mul_right _ hbound
      _ = D^2*(2*g) := by ring
      _ ≤ D^2*p := Nat.mul_le_mul_left _ h2g
    omega
  rw [ep] at eg
  have hkd : k*D < M := by
    suffices hh : k*D*p < M*p from Nat.lt_of_mul_lt_mul_right hh
    rw [mul_assoc,eg]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k dp.le) hk
  refine ⟨rfl,eg.symm,?_⟩
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,by omega,dp,by omega⟩
  · exact .inr (.inl ⟨rfl,rfl,by omega,dp,by omega⟩)
  · exact .inr (.inr ⟨rfl,rfl,by omega,dp,by omega⟩)


/-- The improved size bound for six directions is essential. -/
def Bstar (M k p j : ℕ) : ℕ :=
  if M = 6 then max (max (2*p + (6*p - 2*j) - 1) (p+j)) (3*p) else k*p+j

def reverseCap (k : ℕ) : ℕ := if k = 3 then 2 else k

theorem Direction.degree_lt_twice {M D k p j : ℕ} (h : Direction M D k p j) :
    reverseCap k < 2*D := by
  rcases h with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩ <;> decide

/-- Strict negativity for every positive scale. B may be any sharper bound. -/
theorem resultant_exponent_neg {M D k p j r B dX dY : ℕ}
    (h : Direction M D k p j) (hp : 0 < p) (hr : r = M*p)
    (hx : dX ≤ reverseCap k) (hy : dY ≤ reverseCap k) (hb : B ≤ Bstar M k p j) :
    (p : ℤ)*dX*dY + (D : ℤ)*((B : ℤ)-r) < 0 := by
  suffices hw : p*(dX*dY)+D*B < D*r by
    rw [mul_assoc,mul_sub]
    rw [← add_sub_assoc,sub_neg]
    exact_mod_cast hw
  have hm := Nat.mul_le_mul_left p (Nat.mul_le_mul hx hy)
  subst r
  rcases h with ⟨rfl,rfl,rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩ <;>
    norm_num [reverseCap,Bstar] at hm hb ⊢ <;> omega


/-- A set and its inverse translate have at most twice its cardinality. -/
theorem adjacent_outside {α : Type} [Fintype α] (σ : Equiv.Perm α)
    (s : Finset α) (h : 2*s.card < Fintype.card α) :
    ∃ a, a ∉ s ∧ σ a ∉ s := by
  classical
  have hn := Finset.card_union_le s (s.map σ.symm.toEmbedding)
  rw [Finset.card_map] at hn
  by_contra! bad
  have he : s ∪ s.map σ.symm.toEmbedding = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    by_cases ha : a ∈ s
    · exact Finset.mem_union.mpr (.inl ha)
    · exact Finset.mem_union.mpr (.inr (Finset.mem_map.mpr ⟨σ a,bad a ha,σ.symm_apply_apply _⟩))
  rw [he,Finset.card_univ] at hn
  omega

/-- Tower-law arithmetic for the compositum of two adjacent directions. -/
theorem Direction.no_small_pair {M D k p j a b e : ℕ} (h : Direction M D k p j)
    (ha : a < D) (hb : b < D) (he : 0 < e) (hab : e ≤ a*b)
    (hφ : M.totient ∣ e) (h1 : a ∣ e) (h2 : b ∣ e) : False := by
  have ht := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · rw [phi6] at hφ; norm_num at ht; omega
  · rw [phi8] at hφ; norm_num at ht; omega
  · rw [phi24] at hφ; norm_num at ht
    have he8 : e = 8 := by omega
    subst e
    have hal : a ≤ 2 := by by_contra! hl; have : a = 3 := (by omega); subst a; omega
    have hbl : b ≤ 2 := by by_contra! hl; have : b = 3 := (by omega); subst b; omega
    have := Nat.mul_le_mul hal hbl
    omega

end StanleyM3.HFT
