module
public import StanleyM3.Shared.Pencil

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma label)
variable {S T : Type} [CommRing S] [CommRing T] (φ : Z →+* S)

def pencil (f : RTree → Z) (l : Multiset RTree) := lin (atom φ) (fun x => C (φ (f x))) l
def residual (f : RTree → Z) (l h : Multiset RTree) (j : ℕ) :=
  (pencil φ f l - pencil φ f h).coeff j

theorem natural_atom (σ : S →+* T) (x : RTree) :
    (atom φ x).map σ = atom (σ.comp φ) x := by
  change ((weight (Qz x)).map φ).map σ = _
  rw [Polynomial.map_map];rfl

theorem natural_pencil (σ : S →+* T) (f : RTree → Z) (l : Multiset RTree) :
    (pencil φ f l).map (mapRingHom σ) = pencil (σ.comp φ) f l := by
  rw [pencil,lin_map]
  have hg : mapRingHom σ ∘ atom φ = atom (σ.comp φ) := funext (natural_atom φ σ)
  have hf : mapRingHom σ ∘ (fun z => C (φ (f z))) = fun x => C ((σ.comp φ) (f x)) :=
    funext fun _ => Polynomial.map_C σ
  rw [hg,hf];rfl

theorem natural_residual (σ : S →+* T) (f : RTree → Z) (l h : Multiset RTree) (j : ℕ) :
    (residual φ f l h j).map σ = residual (σ.comp φ) f l h j := by
  change mapRingHom σ _ = _
  rw [residual,← coeff_map,Polynomial.map_sub,natural_pencil,natural_pencil];rfl

theorem residual_zero {f : RTree → Z}
    (he : (residual embed f l h j).coeff i = 0) :
    (residual φ f l h j).coeff i = 0 := by
  have h₁ := natural_residual (RingHom.id Z) embed f l h j
  rw [RingHom.comp_id] at h₁
  rw [← h₁,coeff_map] at he
  have hz := injective (he.trans (map_zero embed).symm)
  have h₂ := natural_residual (RingHom.id Z) φ f l h j
  rw [RingHom.comp_id] at h₂
  rw [← h₂,coeff_map,hz,map_zero]

variable {G₀ : Z} {f : RTree → Z}

theorem pencil_scale (k : ℕ) (hc : ∀ y ∈ l, θ k y - θ k x = G₀ * f y) (j : ℕ) :
    wt ((Pairing.pencil (fun y => label k y - label k x) l).coeff j) =
      (C (embed G₀) * X^k)^j * (pencil embed f l).coeff j := by
  have e : ∀ y ∈ l, (1 : R[X]) * wt (label k y-label k x) =
      (C (embed G₀)*X^k) * C (embed (f y)) := by
    intro y hy
    have hh := congrArg embed (hc y hy)
    rw [map_sub,embed_θ,embed_θ,map_mul] at hh
    rw [one_mul,map_sub,show Pure k (label k y) from layer_pure ..,
      show Pure k (label k x) from layer_pure ..,← sub_mul,← map_sub,hh,map_mul,mul_right_comm]
  have he := lin_scale (f:=fun y => wt (label k y-label k x))
    (f':=fun y => C (embed (f y))) (atom embed) e j
  rw [one_pow,one_mul] at he
  rw [← show (mapRingHom wt.toRingHom (Pairing.pencil (fun y => label k y-label k x) l)).coeff j =
        wt ((Pairing.pencil (fun y => label k y-label k x) l).coeff j) from coeff_map ..]
  change ((lin Q _ l).map wt.toRingHom).coeff j = _
  rw [lin_map,show wt.toRingHom ∘ Q = atom embed from (funext atom_embed).symm]
  exact he


theorem residual_scale (k : ℕ) (hc : ∀ y ∈ l+h, θ k y - θ k x = G₀ * f y)
    (i j : ℕ) :
    layer (Pairing.panel l h (fun y => label k y-label k x) j) (i+k*j) =
      (embed G₀)^j * (residual embed f l h j).coeff i := by
  rw [Pairing.panel,coeff_sub,layer,map_sub,pencil_scale k
    (fun y hy => hc y (Multiset.mem_add.mpr (.inl hy))),pencil_scale k
      (fun y hy => hc y (Multiset.mem_add.mpr (.inr hy))),← mul_sub,mul_pow,← map_pow,
      ← pow_mul,mul_right_comm,coeff_mul_X_pow,coeff_C_mul]
  rfl

theorem residual_low (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ y ∈ l+h, θ k y - θ k x = G₀ * f y)
    (hi : j*a+(i+k*j) ≤ (m-1)*a+s) : (residual φ f l h j).coeff i = 0 := by
  let w := g.stage le_rfl g.short g.upper
  have ht := w.theta (.inr rfl)
  have h₀ := w.constant (Pairing.low_layer x.P (le_refl k))
  have eq := w.weight_low (ht.minus h₀) hi
  change layer (Pairing.panel l h (fun y => label k y-label k x) j) _ = 0 at eq
  rw [residual_scale k hc] at eq
  exact residual_zero φ ((mul_eq_zero.mp eq).resolve_left
    (pow_ne_zero j (fun e => hg (injective (e.trans (map_zero embed).symm)))))

theorem residual_prefix (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ y ∈ l+h, θ k y - θ k x = G₀ * f y)
    (hj : j ≤ m-2) : X^(a-k*j) ∣ residual φ f l h j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hma := Nat.mul_le_mul_right a (show j+1 ≤ m-1 by have := g.three;omega)
  rw [Nat.succ_mul] at hma
  exact residual_low φ g hg hc (by omega)

end StanleyM3.Shared
