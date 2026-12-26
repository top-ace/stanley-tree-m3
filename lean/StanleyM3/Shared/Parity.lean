module
public import StanleyM3.Shared.Normalize
public import StanleyM3.HFT.PureDivisors
@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
open Pairing (Gamma label)

/-- Some prime divisor survives the two-colour pigeonhole test. -/
theorem shade_prime {z : Z} (hn : z ≠ 0) (hz : shade z = 0) :
    ∃ p, Prime p ∧ p ∣ z ∧ shade p = 0 := by
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ z hu => exact ((hu.map shade).ne_zero hz).elim
  | h₃ b p hb hp ih =>
    rw [map_mul,mul_eq_zero] at hz
    rcases hz with he|he
    · exact ⟨p,hp,dvd_mul_right _ _,he⟩
    obtain ⟨z,hz,hd,hs⟩ := ih hb he
    exact ⟨z,hz,hd.trans (dvd_mul_left _ _),hs⟩

theorem avoid_constants {z : Z} (hp : Prime z)
    (hc : ∀ p : ℕ, p.Prime → ¬ MvPolynomial.C (p:ℤ) ∣ z) (n : ℤ) (hn : n ≠ 0) :
    ¬ z ∣ MvPolynomial.C n := by
  induction n using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ n hu => exact fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (hu.map _))
  | h₃ n p h hp' ih =>
    rw [map_mul,hp.dvd_mul]
    rintro (hd|hd)
    · have ha := hp.irreducible.dvd_symm ((MvPolynomial.prime_C_iff ℕ).mpr hp').irreducible hd
      apply hc _ (Int.prime_iff_natAbs_prime.mp hp')
      rw [Int.natCast_natAbs]
      rcases le_total 0 p with ht|ht
      · rw [abs_of_nonneg ht];exact ha
      rw [abs_of_nonpos ht,map_neg,neg_dvd];exact ha
    exact ih h hd

structure EvenPrime (z : Z) : Prop where
  prime : Prime z
  even_key : shade z = 0
  no_const : ∀ p : ℕ, p.Prime → ¬ MvPolynomial.C (p:ℤ) ∣ z
  pure : Pure (wt (embed z)).natDegree (embed z)

theorem EvenPrime.primitive {z : Z} (p : EvenPrime z) : HFT.PrimitiveRep (embed z) z := by
  refine ⟨Associated.refl _,fun n hn => ?_⟩
  by_contra h
  have h₀ : n ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_dvd_iff] at hn
    exact p.prime.ne_zero hn
  obtain ⟨d,hd⟩ := hn
  rcases p.prime.irreducible.isUnit_or_isUnit hd with h₁|h₁
  · exact h (by simpa using h₁.map MvPolynomial.constantCoeff)
  exact avoid_constants p.prime p.no_const n h₀ (by rw [hd];simpa using mul_dvd_mul_left (MvPolynomial.C n : Z) (isUnit_iff_dvd_one.mp h₁))

/-- Apply HFT before passing to a field. No assertion about preservation
of irreducibility under base change is needed. -/
theorem EvenPrime.distinguishes {z : Z} (p : EvenPrime z) (hn : x ≠ y)
    (he : x.order = y.order) : ¬ embed z ∣ x.P-y.P := by
  intro hd
  have h₀ : embed z ≠ 0 := (map_ne_zero_iff _ injective).mpr p.prime.ne_zero
  obtain ⟨c,F,e,hk⟩ := factor_normal hn he p.pure h₀ (dvd_refl _) hd
  have ha : (key z:ℚ) = c := by
    rw [← key_embed,e,map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,HFT.cut]
  have hub : IsUnit (key z) := by
    apply p.primitive.2
    refine ⟨F,injective ?_⟩
    rw [map_mul,show embed (MvPolynomial.C (key z)) = MvPolynomial.C c from
      (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C ha)]
    exact e
  exact (hub.map (Int.castRingHom (ZMod 2))).ne_zero p.even_key

theorem Data.parity (g : Data a m s k l h u) :
    ∃ z, EvenPrime z ∧ ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ z ∣ g.beta x-g.beta y := by
  have hn : l.Nodup := Multiset.Nodup.of_map _ g.simple
  have ht : (Finset.univ : Finset (ZMod 2)).card < l.toFinset.card := by
    rw [Finset.card_univ,ZMod.card,Multiset.toFinset_card_of_nodup hn,g.lenL]
    exact g.three
  obtain ⟨x,hx,y,hy,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun x => shade (g.beta x)) ht (fun _ _ => Finset.mem_univ _)
  rw [Multiset.mem_toFinset] at hx hy
  obtain ⟨z,hz,hd,hs⟩ := shade_prime (sub_ne_zero.mpr (g.beta_ne hx hy hne))
    (by rw [map_sub,he,sub_self])
  refine ⟨z,⟨hz,hs,fun p hp h => g.primitive hx hy hne p hp (h.trans hd),?_⟩,x,hx,y,hy,hne,hd⟩
  have he' := g.difference (x:=x) (y:=y) (by simp [hx]) (by simp [hy])
  have he'' : embed (θ k x-θ k y) = layer (x.P-y.P) k := by
    rw [map_sub,embed_θ,embed_θ,label,label,layer,layer,layer,map_sub,coeff_sub]
  apply pure_dvd (layer_pure (x.P-y.P) k)
  · rw [← he'',he',map_ne_zero_iff _ injective]
    exact mul_ne_zero g.nonzero (sub_ne_zero.mpr (g.beta_ne hx hy hne))
  rw [← he'',he']
  exact map_dvd _ (hd.trans (dvd_mul_left _ _))

end StanleyM3.Shared
