module
public import StanleyM3.Shared.ClassDescent

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma label)
open scoped Classical

structure Data (a m s k : ℕ) (l h u : Multiset RTree) extends Gamma a m s k l h u where
  paired : l.map (label k) = h.map (label k)
  base : RTree
  mem : base ∈ l
  G : Z
  nonzero : G ≠ 0
  beta : RTree → Z
  eqn : ∀ x ∈ l+h, θ k x - θ k base = G * beta x
  reduced : ∀ z : Z, (∀ x ∈ l+h, z ∣ beta x) → IsUnit z

theorem normalize (g : Gamma a m s k l h u) (e : l.map (label k) = h.map (label k)) :
    Nonempty (Data a m s k l h u) := by
  classical
  obtain ⟨w,hw⟩ := g.exists_left
  let _ := Classical.arbitrary (NormalizedGCDMonoid Z)
  let T := (l+h).toFinset
  let v := fun x => θ k x-θ k w
  let G := T.gcd v
  have ne : G ≠ 0 := by
    intro hz
    have he (x) (hx : x ∈ l+h) : label k x = label k w := by
      have hd : G ∣ v x := Finset.gcd_dvd (Multiset.mem_toFinset.mpr hx)
      rw [hz,zero_dvd_iff] at hd
      rw [← embed_θ,← embed_θ]
      exact congrArg embed (sub_eq_zero.mp hd)
    exact g.varying (fun x hx y hy => (he x hx).trans (he y hy).symm)
  have h (x) (hx : x ∈ l+h) : ∃ b, v x = G*b := Finset.gcd_dvd (Multiset.mem_toFinset.mpr hx)
  choose! f hf using h
  refine ⟨⟨g,e,w,hw,G,ne,f,hf,?_⟩⟩
  intro z hz
  have h₁ : G*z ∣ G := by
    apply Finset.dvd_gcd
    intro x hx
    have hx' := Multiset.mem_toFinset.mp hx
    rw [hf x hx']
    exact mul_dvd_mul_left G (hz x hx')
  obtain ⟨t,ht⟩ := h₁
  exact isUnit_of_dvd_one ⟨t,mul_left_cancel₀ ne (by rw [mul_one,← mul_assoc];exact ht)⟩

namespace Data
variable (g : Data a m s k l h u)
include g

theorem labels : l.map (θ k) = h.map (θ k) := by
  apply Multiset.map_injective injective
  simp only [Multiset.map_map,Function.comp_def,embed_θ,g.paired]

theorem base_zero : g.beta g.base = 0 := by
  have h := g.eqn g.base (by simp [g.mem])
  rw [sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left g.nonzero

theorem difference (hx : x ∈ l+h) (hy : y ∈ l+h) :
    θ k x - θ k y = g.G * (g.beta x - g.beta y) := by
  rw [mul_sub,← g.eqn x hx,← g.eqn y hy,sub_sub_sub_cancel_right]

theorem matched : l.map g.beta = h.map g.beta := by
  have hv : Function.Injective (fun b : Z => g.G*b) := fun _ _ h => mul_left_cancel₀ g.nonzero h
  apply Multiset.map_injective hv
  have he (w : Multiset RTree) (hw : ∀ z ∈ w, z ∈ l+h) :
      (w.map g.beta).map (fun b => g.G*b) = (w.map (θ k)).map (fun b => b-θ k g.base) := by
    rw [Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl (fun z hz => (g.eqn z (hw _ hz)).symm)
  rw [he l (fun z hz => by simp [hz]),he h (fun z hz => by simp [hz]),g.labels]

theorem simple : (l.map (label k)).Nodup :=
  g.toPair.repeated g.positive g.short g.failure.prefix g.common_slope g.varying g.paired

theorem beta_ne (hx : x ∈ l) (hy : y ∈ l) (hn : x ≠ y) : g.beta x ≠ g.beta y := by
  intro he
  have ht := g.difference (x:=x) (y:=y) (by simp [hx]) (by simp [hy])
  rw [he,sub_self,mul_zero,sub_eq_zero] at ht
  exact hn (Multiset.inj_on_of_nodup_map g.simple x hx y hy (by rw [← embed_θ,ht,embed_θ]))

end Data


namespace Data
variable (g : Data a m s k l h u)
include g
theorem not_constant {S : Type} [CommRing S] (φ : Z →+* S) {z : Z} (hn : ¬ IsUnit z)
    (hφ : ∀ b, φ b = 0 → z ∣ b) : ¬Common l (fun x => φ (g.beta x)) := by
  intro he
  have hh (x) (hx : x ∈ l) : φ (g.beta x) = 0 :=
    (he x hx g.base g.mem).trans (by simp only [g.base_zero,map_zero])
  apply hn
  apply g.reduced
  intro x hx
  apply hφ
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact hh x hx
  obtain ⟨w,hw,he'⟩ := Multiset.mem_map.mp
    (show g.beta x ∈ l.map g.beta by rw [g.matched];exact Multiset.mem_map_of_mem _ hx)
  rw [← he']
  exact hh w hw

theorem distinct_prime {z : Z} (hz : Prime z) (hn : ¬ z ∣ differenceZ l h)
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : ¬ z ∣ g.beta x-g.beta y := by
  let I := Ideal.span {z}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hz.ne_zero).mpr hz
  let K := FractionRing (Z ⧸ I)
  let φ := (algebraMap (Z ⧸ I) K).comp (Ideal.Quotient.mk I)
  have e (b : Z) : φ b = 0 ↔ z ∣ b := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have h' := distinct_mod φ g.toGamma g.nonzero (fun _ hx _ hy => g.difference hx hy)
    g.matched (fun h => hn ((e _).mp h)) (g.not_constant φ hz.not_isUnit (fun b => (e b).mp))
  intro hd
  have he := (e _).mpr hd
  rw [map_sub,sub_eq_zero] at he
  exact hne (Multiset.inj_on_of_nodup_map h' _ hx _ hy he)

theorem primitive (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) (p : ℕ) (hp : p.Prime) :
    ¬ MvPolynomial.C (p:ℤ) ∣ g.beta x - g.beta y := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact g.distinct_prime ((MvPolynomial.prime_C_iff _).mpr (Nat.prime_iff_prime_int.mp hp))
    (sum_primitive g.toPair p) hx hy hne

end Data

end StanleyM3.Shared
