module
public import StanleyM3.HFT.AffineUnits
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Affine
variable {G : Type} [Group G] {m n p e : ℕ}

def orbit (A : Affine G m) (x : ZMod m) := Set.range (fun g => A.act g x)

theorem crt_pair (h : m.Coprime n) (x : ZMod (m*n)) :
    ZMod.chineseRemainder h x =
      (ZMod.castHom (dvd_mul_right m n) (ZMod m) x,
       ZMod.castHom (dvd_mul_left n m) (ZMod n) x) := by
  exact DFunLike.congr_fun (RingHom.ext_zmod (ZMod.chineseRemainder h).toRingHom
    ((ZMod.castHom (dvd_mul_right m n) (ZMod m)).prod
    (ZMod.castHom (dvd_mul_left n m) (ZMod n)))) x

/-- Bound the number of multiplier pairs by the size of the second
projection times the first image of its kernel. -/
theorem card_pair {H L J : Type} [Group H] [Group L] [Group J] [Finite L] [Finite J]
    (f : G →* H) (b : G →* L) (c : G →* J)
    (hs : ∀ x y, b x = b y → c x = c y → f x = f y) :
    Nat.card f.range ≤ Nat.card (b.comp c.ker.subtype).range * Nat.card c.range := by
  let s : f.range → G := fun x => x.property.choose
  have es : ∀ x, f (s x) = x.val := fun x => x.property.choose_spec
  let t : c.range → G := fun x => x.property.choose
  let v : f.range → c.range := fun x => c.rangeRestrict (s x)
  have et : ∀ x, c (t (v x)) = c (s x) := fun x => (v x).property.choose_spec
  let w : f.range → c.ker := fun x => ⟨s x * (t (v x))⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,et,mul_inv_cancel]⟩
  let u := (b.comp c.ker.subtype).rangeRestrict
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun x : f.range => (u (w x), v x))
  intro x y h
  have h2 : v x = v y := (Prod.mk.inj h).2
  have h1 : b (s x * (t (v x))⁻¹) = b (s y * (t (v y))⁻¹) :=
    congrArg (fun z : (b.comp c.ker.subtype).range => z.val) (Prod.mk.inj h).1
  rw [h2,map_mul,map_mul] at h1
  apply Subtype.ext
  rw [← es x,← es y]
  exact hs _ _ (mul_right_cancel h1) (congrArg (fun z : c.range => z.val) h2)

theorem orbit_product [NeZero m] [NeZero n] (A : Affine G (m*n)) (hc : m.Coprime n)
    (x : ZMod m) (y : ZMod n) {d : ℕ} (w : Fin d → G)
    (hx : Function.Injective (fun i => (A.reduce (dvd_mul_right m n)).act (w i) x))
    (hy : ∀ i, (A.reduce (dvd_mul_left n m)).act (w i) y = y) :
    ∃ z, d * Nat.card ((A.reduce (dvd_mul_left n m)).orbit y) ≤ Nat.card (A.orbit z) := by
  let B := A.reduce (dvd_mul_right m n)
  let C := A.reduce (dvd_mul_left n m)
  obtain ⟨z,hz⟩ := (ZMod.chineseRemainder hc).surjective (x,y)
  rw [crt_pair,Prod.mk.injEq] at hz
  let s : C.orbit y → G := fun u => u.property.choose
  have es : ∀ u, C.act (s u) y = u.val := fun u => u.property.choose_spec
  let F : Fin d × C.orbit y → A.orbit z :=
    fun t => ⟨A.act (s t.2 * w t.1) z,⟨_,rfl⟩⟩
  refine ⟨z,?_⟩
  have hi : Function.Injective F := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have h0 : A.act (s u * w i) z = A.act (s v * w j) z :=
      congrArg (fun a : A.orbit z => a.val) h
    have h1 := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) h0
    rw [reduce_act,reduce_act,hz.2,act_mul,act_mul,hy,hy] at h1
    have hu : u = v := Subtype.ext ((es u).symm.trans (h1.trans (es v)))
    subst v
    have h2 := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) h0
    rw [reduce_act,reduce_act,hz.1,act_mul,act_mul] at h2
    exact Prod.ext (hx (B.act_injective (s u) h2)) rfl
  have hn := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_fin] at hn
  exact hn


/-- Take the n-th power to kill every residual translation. Since
the local unit group has order coprime to n, its multiplier retains
its full order. This bypasses a translation-kernel quotient. -/
theorem primary_step {c : ℕ} (hp : p.Prime) (hn : 0 < n) (hc : (p^e).Coprime n)
    (ht : (p^e).totient.Coprime n) (A : Affine G (p^e*n)) (y : ZMod n)
    (hy : Nat.card (A.reduce (dvd_mul_left n (p^e))).a.range ≤
      Nat.card ((A.reduce (dvd_mul_left n (p^e))).orbit y)) :
    (let f := (A.reduce (dvd_mul_right (p^e) n)).a.comp
       (A.reduce (dvd_mul_left n (p^e))).a.ker.subtype
     ∃ g, Nat.card f.range ≤ c * orderOf (f g)) →
    ∃ z, Nat.card A.a.range ≤ c * Nat.card (A.orbit z) := by
  intro hg0
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let B := A.reduce (dvd_mul_right (p^e) n)
  let C := A.reduce (dvd_mul_left n (p^e))
  let f := B.a.comp C.a.ker.subtype
  have hcard : Nat.card A.a.range ≤ Nat.card f.range * Nat.card C.a.range := by
    apply card_pair
    intro x y h1 h2
    apply Units.ext
    apply (ZMod.chineseRemainder hc).injective
    rw [crt_pair,crt_pair]
    exact Prod.ext (congrArg (fun u : (ZMod (p^e))ˣ => u.val) h1)
      (congrArg (fun u : (ZMod n)ˣ => u.val) h2)
  obtain ⟨g,hg⟩ := hg0
  have hcop : (orderOf (B.a g.val)).Coprime n := by
    apply Nat.Coprime.of_dvd_left _ ht
    rw [← ZMod.card_units_eq_totient,← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard _
  have ho : orderOf (B.a (g.val^n)) = orderOf (f g) := by
    rw [map_pow,orderOf_pow' _ hn.ne',hcop.gcd_eq_one,Nat.div_one]
    rfl
  rw [← ho] at hg
  obtain ⟨x,hx⟩ := local_orbit hp B (g.val^n)
  obtain ⟨z,hz⟩ := A.orbit_product hc x y
    (fun i : Fin (orderOf (B.a (g.val^n))) => (g.val^n)^i.val) hx (by
      intro i
      rw [← pow_mul,Nat.mul_comm n i.val,pow_mul]
      apply fixes_pow
      rw [map_pow,show C.a g.val = 1 from g.property,one_pow])
  refine ⟨z,hcard.trans ?_⟩
  exact (Nat.mul_le_mul hg hy).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hz)

/-- Affine orbit bound for arbitrary groups acting on Z/mZ through
affine maps. No faithfulness or splitting hypothesis is needed. -/
theorem orbits (hm : 0 < m) (A : Affine G m) :
    ∃ x, Nat.card A.a.range ≤ loss m * Nat.card (A.orbit x) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 1
    · subst m
      have h1 : Subsingleton A.a.range := inferInstance
      have h2 : Nonempty (A.orbit 0) := ⟨⟨_,1,rfl⟩⟩
      refine ⟨0,?_⟩
      rw [Nat.card_unique,show loss 1 = 1 by decide,one_mul]
      exact Nat.card_pos
    obtain ⟨p,e,n,hp,rfl,hn,hlt,hc,ht,ho⟩ := least_prime_split (by omega : 1 < m)
    obtain ⟨y,hy⟩ := ih n hlt hn (A.reduce (dvd_mul_left n (p^e)))
    have hn8 : ¬ 8 ∣ n := fun hd => ho (dvd_trans (by decide : 2 ∣ 8) hd)
    rw [loss,ite_eq_right hn8,one_mul] at hy
    obtain ⟨z,hz⟩ := primary_step hp hn hc ht A y hy (large_order hp _)
    refine ⟨z,hz.trans (Nat.mul_le_mul_right _ ?_)⟩
    unfold loss
    split
    · next h8 => rw [ite_eq_left (dvd_mul_of_dvd_left h8 _)]
    · split <;> decide

end StanleyM3.HFT.Affine
