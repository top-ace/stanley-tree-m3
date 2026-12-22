module
public import StanleyM3.HFT.AffineOrbits
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Affine
variable {G : Type} [Group G] {m n p e : ℕ}

/-- The cyclic quotient by ±1 is faithful on any multiplier subgroup
congruent to 1 modulo four. -/
theorem four_order (h4 : 4 ∣ 2^e) (f : G →* (ZMod (2^e))ˣ)
    (hf : ∀ g, ZMod.castHom h4 (ZMod 4) (f g : ZMod (2^e)) = 1) :
    ∃ g, Nat.card f.range ≤ 1 * orderOf (f g) := by
  let N := Subgroup.zpowers (-1 : (ZMod (2^e))ˣ)
  let π := QuotientGroup.mk' N
  let ψ := π.comp f.range.subtype
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro x hx
    have h : x.val ∈ (QuotientGroup.mk' N).ker := hx
    rw [QuotientGroup.ker_mk'] at h
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [neg_one_zpow_eq_ite] at hi
    split at hi
    · exact Subgroup.mem_bot.mpr (Subtype.ext hi.symm)
    · obtain ⟨g,hg⟩ := x.property
      have h1 := hf g
      rw [hg,← hi,Units.val_neg,Units.val_one,map_neg,map_one] at h1
      exact ((by decide : (-1 : ZMod 4) ≠ 1) h1).elim
  let _ := isCyclic_of_injective ψ hinj
  obtain ⟨g,hg⟩ := cyclic_order (MonoidHom.id f.range)
  obtain ⟨w,hw⟩ := g.property
  refine ⟨w,?_⟩
  rw [one_mul,hw,Subgroup.orderOf_coe]
  have h : orderOf g = Nat.card ((MonoidHom.id f.range).range) := hg
  rw [h]
  exact Nat.card_le_card_of_injective (MonoidHom.id f.range).rangeRestrict
    (fun _ _ he => congrArg (fun u : (MonoidHom.id f.range).range => u.val) he)

theorem reduce_reduce (A : Affine G m) {d : ℕ} (hd : d ∣ n) (hn : n ∣ m) (g : G) :
    ZMod.castHom hd (ZMod d) ((A.reduce hn).a g : ZMod n) =
    ((A.reduce (hd.trans hn)).a g : ZMod d) := by
  rw [reduce_a,reduce_a,← RingHom.comp_apply,ZMod.castHom_comp]

theorem four_orbit (hm : 0 < m) (h4 : 4 ∣ m) (A : Affine G m)
    (ha : ∀ g, (A.reduce h4).a g = 1) :
    ∃ z, Nat.card A.a.range ≤ Nat.card (A.orbit z) := by
  obtain ⟨p,e,n,hp,rfl,hn,hlt,hc,ht,ho⟩ := least_prime_split
    (show 1 < m from lt_of_lt_of_le (by decide) (Nat.le_of_dvd hm h4))
  have hpn : 4 ∣ p^e := Nat.Coprime.dvd_of_dvd_mul_right
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 2) h4
  have he : 2 ∣ p^e := dvd_trans (by decide : 2 ∣ 4) hpn
  have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow he)
  subst p
  obtain ⟨y,hy⟩ := orbits hn (A.reduce (dvd_mul_left n (2^e)))
  have hn8 : ¬ 8 ∣ n := fun h => ho (dvd_trans (by decide : 2 ∣ 8) h)
  rw [loss,ite_eq_right hn8,one_mul] at hy
  have hh := primary_step (c := 1) hp hn hc ht A y hy
  suffices hs : ∃ z, Nat.card A.a.range ≤ 1 * Nat.card (A.orbit z) by simpa using hs
  apply hh
  apply four_order hpn
  intro g
  change ZMod.castHom hpn _ ((A.reduce (dvd_mul_right (2^e) n)).a g.val : ZMod (2^e)) = 1
  rw [reduce_reduce,ha,Units.val_one]


def restrict (A : Affine G m) (S : Subgroup G) : Affine S m where
  a := A.a.comp S.subtype
  b g := A.b g
  mul g h := A.mul g h

def stabilizer (A : Affine G m) (x : ZMod m) : Set G := {g | A.act g x = x}

theorem four_card : Nat.card (ZMod 4)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  exact Nat.totient_prime_pow_succ Nat.prime_two 1

/-- After removing translations, even projection modulo four suffices.
The same point realizes the orbit estimate and injectivity modulo eight. -/
theorem mod8_injective (hm : 0 < m) (h8 : 8 ∣ m) (A : Affine G m)
    (hinj : Function.Injective A.a) :
    ∃ x, Set.InjOn (A.reduce h8).a (A.stabilizer x) ∧ Nat.card (A.stabilizer x) ≤ 2 ∧
      Nat.card A.a.range ≤ 2 * Nat.card (A.orbit x) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : Finite G := Finite.of_injective _ hinj
  have hd : 4 ∣ 8 := by decide
  let h4 := hd.trans h8
  let C := (A.reduce h4).a
  let B := A.restrict C.ker
  obtain ⟨x,hx⟩ := four_orbit hm h4 B (fun g => g.property)
  have hB : Function.Injective B.a := hinj.comp (Subgroup.subtype_injective _)
  have hcard : Nat.card C.ker ≤ Nat.card (B.orbit x) :=
    (Nat.card_le_card_of_injective B.a.rangeRestrict (fun _ _ e =>
      hB (congrArg (fun w : B.a.range => w.val) e))).trans hx
  let v : C.ker → B.orbit x := fun g => ⟨B.act g x, g,rfl⟩
  have hv : Function.Surjective v := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have hi := ((Nat.bijective_iff_surjective_and_card v).mpr
    ⟨hv,le_antisymm hcard (Nat.card_le_card_of_surjective v hv)⟩).1
  have hi4 : Set.InjOn C (A.stabilizer x) := by
    intro g hg k hk he
    change A.act g x = x at hg
    change A.act k x = x at hk
    let u : C.ker := ⟨k⁻¹*g,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]⟩
    have hu : v u = v 1 := by
      apply Subtype.ext
      change A.act (k⁻¹*g) x = A.act 1 x
      rw [act_mul,hg,← hk,← act_mul,inv_mul_cancel,hk]
    have hue : k⁻¹*g = 1 := congrArg (fun t : C.ker => t.val) (hi hu)
    exact inv_mul_eq_one.mp hue |>.symm
  refine ⟨x,?_,?_,?_⟩
  · intro g hg k hk h
    apply hi4 hg hk
    apply Units.ext
    change ((A.reduce (hd.trans h8)).a g : ZMod 4) = ((A.reduce (hd.trans h8)).a k : ZMod 4)
    rw [← reduce_reduce A hd h8 g,← reduce_reduce A hd h8 k,h]
  · rw [← four_card]
    exact Nat.card_le_card_of_injective (fun g : A.stabilizer x => C g)
      fun g k h => Subtype.ext (hi4 g.property k.property h)
  · have h1 : Nat.card C.range ≤ 2 := by
      rw [← four_card]
      exact Nat.card_le_card_of_injective C.range.subtype (Subgroup.subtype_injective _)
    have h2 : Nat.card (B.orbit x) ≤ Nat.card (A.orbit x) := by
      have hs : B.orbit x ⊆ A.orbit x := by
        rintro _ ⟨g,rfl⟩; exact ⟨g.val,rfl⟩
      exact Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
    have h3 := card_pair A.a A.a C (fun _ _ e _ => e)
    exact h3.trans ((Nat.mul_le_mul (hx.trans h2) h1).trans_eq (mul_comm _ _))

end StanleyM3.HFT.Affine
