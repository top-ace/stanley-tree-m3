module
public import StanleyM3.Shared.Raw

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Polynomial.Bivariate
variable {S : Type} [CommRing S]

theorem board_base (A f : RTree → S) (l : Multiset RTree) (j : ℕ) :
    ((board A f l).coeff j).coeff 0 = (lin A f l).coeff j := by
  rw [← constantCoeff_apply,← coeff_map,board,lin_map]
  have e : constantCoeff ∘ (fun x => C (A x)+X) = A := by
    funext x
    simp only [Function.comp_def,constantCoeff_apply,coeff_add,coeff_C_zero,coeff_X_zero,add_zero]
  rw [e,show constantCoeff ∘ (fun x => C (f x)) = f from funext fun x => coeff_C_zero]

theorem grid_base (φ : Z →+* S) (f : RTree → Z) (l h : Multiset RTree) (i j : ℕ) :
    (((grid φ f l h).coeff i).coeff j).coeff 0 = (residual φ f l h j).coeff i := by
  rw [grid_entry,coeff_sub,coeff_sub,board_base,board_base,residual,coeff_sub];rfl

theorem lin_swap (A f : RTree → S[X]) (l : Multiset RTree) :
    swap (lin A f l) = (l.map fun x => incline (A x) (f x)).prod := by
  rw [lin,map_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,map_add,map_mul,swap_C,swap_Y,incline]

theorem incline_sub (A B F G : S[X]) : incline A B-incline F G = incline (A-F) (B-G) := by
  rw [incline,incline,incline,Polynomial.map_sub,Polynomial.map_sub];ring

theorem incline_sub_zero (A B G : S[X]) :
    incline A B - C X*G.map C = incline A (B-G) := by
  rw [incline,incline,Polynomial.map_sub];ring

theorem incline_zero (A B : S[X]) : (incline A B).coeff 0 = C (A.coeff 0) + X*C (B.coeff 0) := by
  rw [incline,coeff_add,coeff_C_mul,coeff_map,coeff_map]

theorem incline_dvd {A B : S[X]} (ha : X^n ∣ A) (hb : X^n ∣ B) :
    X^n ∣ incline A B := by
  apply dvd_add
  · exact (show (X:S[X][X])^n = (X^n:S[X]).map C from by
      rw [Polynomial.map_pow,Polynomial.map_X]) ▸ map_dvd (mapRingHom C) ha
  apply dvd_mul_of_dvd_right
  have hh := map_dvd (mapRingHom (C:S →+* S[X])) hb
  change ((X:S[X])^n).map C ∣ B.map C at hh
  rwa [Polynomial.map_pow,Polynomial.map_X] at hh

variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}
def colB (ψ : R →+* K) (a k : ℕ) := readout ψ ∘ slope (a-k)

theorem colB_diff (g : Data a m s k l h u) (φ : Z →+* K) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    colB (extend φ) a k x-colB (extend φ) a k y =
    (C (φ g.G)*X^k)*C (φ (g.beta x)-φ (g.beta y)) := by
  have he := Pairing.slope_difference g.toPair g.failure g.common hy hx
  have hb := congrArg embed (g.difference hx hy)
  rw [map_sub,embed_θ,embed_θ,map_mul] at hb
  simp only [colB,Function.comp_def,← map_sub]
  rw [he,readout,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_sub,show Pure k (Pairing.label k x) from layer_pure ..,
    show Pure k (Pairing.label k y) from layer_pure ..,← sub_mul,← map_sub,hb]
  change ((C (embed g.G * embed (g.beta x-g.beta y))*X^k).map (extend φ)) = _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,
    ← RingHom.comp_apply,extend_embed,← RingHom.comp_apply,extend_embed,map_mul,mul_right_comm]

end StanleyM3.Shared
