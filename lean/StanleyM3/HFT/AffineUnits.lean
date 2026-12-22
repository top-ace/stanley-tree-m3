module
public import StanleyM3.HFT.AffineLocal
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Affine
variable {G : Type} [Group G] {m n p e : ℕ}

def loss (m : ℕ) := if 8 ∣ m then 2 else 1

theorem cyclic_order {H : Type} [Group H] [IsCyclic H] (f : G →* H) :
    ∃ g, orderOf (f g) = Nat.card f.range := by
  obtain ⟨u,h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := f.range)
  obtain ⟨g,hg⟩ := u.property
  exact ⟨g,by rw [hg,Subgroup.orderOf_coe,h]⟩

/-- Quotienting by the sign instead of counting involutions loses at
most a factor two, including for 2^3. -/
theorem sign_bound (f : G →* (ZMod (2^e))ˣ) :
    ∃ g, Nat.card f.range ≤ 2 * orderOf (f g) := by
  let N := Subgroup.zpowers (-1 : (ZMod (2^e))ˣ)
  let π := QuotientGroup.mk' N
  let ψ := π.comp f.range.subtype
  obtain ⟨u,hu⟩ := cyclic_order ψ
  obtain ⟨g,hg⟩ := u.property
  refine ⟨g,?_⟩
  rw [hg,← Subgroup.card_ker_mul_card_range ψ]
  apply Nat.mul_le_mul
  · have h : Nat.card ψ.ker ≤ Nat.card N := by
      let i : ψ.ker → N := fun x => ⟨x.val.val,by
        have hh : x.val.val ∈ (QuotientGroup.mk' N).ker := x.property
        rwa [QuotientGroup.ker_mk'] at hh⟩
      exact Nat.card_le_card_of_injective i fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) he))
    refine h.trans ?_
    unfold N
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (by simp))
  · rw [← hu]
    exact Nat.le_of_dvd (orderOf_pos _) (orderOf_map_dvd π u.val)

theorem large_order (hp : p.Prime) (f : G →* (ZMod (p^e))ˣ) :
    ∃ g, Nat.card f.range ≤ loss (p^e) * orderOf (f g) := by
  by_cases hc : IsCyclic (ZMod (p^e))ˣ
  · obtain ⟨g,hg⟩ := cyclic_order f
    refine ⟨g,?_⟩
    rw [hg]
    have : 1 ≤ loss (p^e) := by unfold loss; split <;> decide
    simpa using Nat.mul_le_mul_right (Nat.card f.range) this
  have h2 : p = 2 := by
    by_contra h
    exact hc (ZMod.isCyclic_units_of_prime_pow p hp h e)
  subst p
  have he : 3 ≤ e := by rw [ZMod.isCyclic_units_two_pow_iff] at hc; omega
  have h8 : 8 ∣ 2^e := pow_dvd_pow 2 he
  rw [loss,ite_eq_left h8]
  exact sign_bound f

/-- Split off the entire primary component at the least prime. In
particular, the remaining modulus is coprime to the local unit order. -/
theorem least_prime_split (hm : 1 < m) :
    ∃ p e n : ℕ, p.Prime ∧ m = p^e*n ∧ 0 < n ∧ n < m ∧
      (p^e).Coprime n ∧ (p^e).totient.Coprime n ∧ ¬ 2 ∣ n := by
  let p := m.minFac
  have hp := Nat.minFac_prime (ne_of_gt hm)
  obtain ⟨e,n,hnd,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.ne_one
  have he : 0 < e := by
    by_contra! he
    have h0 : e = 0 := by omega
    rw [h0,pow_zero,one_mul] at h
    exact hnd (h ▸ Nat.minFac_dvd m : p ∣ n)
  have hn : n ∣ m := ⟨p^e,h.trans (mul_comm _ _)⟩
  have hn0 : 0 < n := by by_contra! hn0; have := Nat.eq_zero_of_le_zero hn0; rw [this,mul_zero] at h; omega
  have hc : p.Coprime n := hp.coprime_iff_not_dvd.mpr hnd
  have hmin : ∀ q, Nat.Prime q → q ∣ n → p < q := by
    intro q hq hd
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le (hd.trans hn))
      (by intro eq; exact hnd (eq.symm ▸ hd))
  refine ⟨p,e,n,hp,h,hn0,?_,hc.pow_left _,?_,?_⟩
  · have hl := Nat.one_lt_pow he.ne' hp.one_lt
    have := Nat.mul_lt_mul_of_pos_right hl hn0
    rw [one_mul] at this
    exact this.trans_eq h.symm
  · rw [Nat.totient_prime_pow hp he]
    apply Nat.Coprime.mul_left (hc.pow_left _)
    apply Nat.coprime_of_dvd
    intro q hq hd he'
    have h1 := hmin q hq he'
    have h2 := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hd
    omega
  · intro heven
    have := hmin 2 Nat.prime_two heven
    have : 2 ≤ p := hp.two_le
    omega

end StanleyM3.HFT.Affine
