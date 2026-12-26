module
public import StanleyM3.Disjoint.Linear
public import StanleyM3.Disjoint.Order

/-! Accounting for a correction at a later order. Once the correction
is present, replacing the segment by its common prefix changes no
coefficient below order d. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial RTree
open Pairing (bracket)
variable {K : Type} [CommRing K] {ι : Type}
variable {l h t : Multiset RTree} {n m k d u : ℕ} {F G D : K[X]}

theorem bracket_sub (l h : Multiset RTree) (f g : RTree → K) :
    bracket l h (fun x => f x - g x) = bracket l h f - bracket l h g := by
  rw [bracket,Multiset.sum_map_sub,Multiset.sum_map_sub,bracket,bracket]
  ring

theorem close_sum {f g : RTree → K[X]} (hc : ∀ x ∈ t, Close n (f x) (g x)) :
    Close n (t.map f).sum (t.map g).sum := by
  induction t using Multiset.induction_on with
  | empty => rw [Multiset.map_zero,Multiset.map_zero]; exact Close.refl ..
  | cons x t ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact (hc x (by simp)).add (ih fun y hy => hc y (by simp [hy]))

theorem bracket_close {f g : RTree → K[X]} (hc : ∀ x ∈ l+h, Close n (f x) (g x)) :
    Close n (bracket l h f) (bracket l h g) :=
  (close_sum (fun x hx => hc x (Multiset.mem_add.mpr (.inl hx)))).sub
    (close_sum (fun x hx => hc x (Multiset.mem_add.mpr (.inr hx))))

theorem replace_power (hg : Close u F G) (hd : X^k ∣ D) (n : ℕ) :
    Close (u+k) ((F+D)^n - F^n) ((G+D)^n-G^n) := by
  have hf := hg.add (Close.refl _ D)
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Close.refl ..
  | succ n ih =>
    have hh (U : K[X]) : (U+D)^(n+1)-U^(n+1) =
        F*((U+D)^n-U^n) + ((U-F)*((U+D)^n-U^n) + (U+D)^n * D) := by ring
    have he : X^k ∣ (G+D)^n-G^n := (Close.plus hd G).pow _
    rw [hh,hh,sub_self,zero_mul,← zero_mul ((G+D)^n-G^n)]
    apply (ih.mul_left _).add
    exact ((show Close u 0 (G-F) from by rw [Close,zero_sub,neg_sub]; exact hg).times he).add
      ((hf.pow n).times hd)

theorem power_corrected {A B H : RTree → K[X]}
    (he : ∀ x ∈ l+h, Close u (A x) (B x))
    (hf : ∀ x ∈ l+h, X^k ∣ H x) (hu : d ≤ u+k)
    (ha : X^d ∣ bracket l h (fun x => (A x+H x)^n))
    (hb : bracket l h (fun x => (B x+H x)^n) = 0)
    (hg : bracket l h (fun x => B x^n) = 0) :
    X^d ∣ bracket l h (fun x => A x^n) := by
  have hc := bracket_close (l := l) (h := h) (f := fun x => (A x+H x)^n-A x^n)
    (g := fun x => (B x+H x)^n-B x^n) (fun x hx => (replace_power (he _ hx) (hf _ hx) n).mono hu)
  rw [bracket_sub,bracket_sub,hb,hg,sub_zero,Close,sub_zero] at hc
  exact (dvd_sub_right ha).mp hc


theorem correction_moments [IsDomain K] {S : Finset ι} {A : RTree → K[X]}
    {B : ι → RTree → K[X]} (hm : Joint l h k m A S B) (hk : 0 < k)
    (hd : d ≤ k) (hu : u ≤ d) {P H : K[X]} (hH : H.coeff 0 = 1)
    {R U Γ V : RTree → K[X]}
    (hR : ∀ x ∈ l+h, Close u (R x) P)
    (hU : Generated (l+h) A S B U)
    (hΓ : Generated (l+h) (Head K A) S (fun i => Head K (B i)) Γ)
    (hV : Generated (l+h) (Head K A) S (fun i => Head K (B i)) V)
    (hv : ∀ x ∈ l+h, X^(d-u) ∣ V x)
    (he : ∀ x ∈ l+h, Close d (U x) (H * (R x * Γ x) + V x)) (hn : n < m) :
    X^d ∣ bracket l h (fun x => (R x * Γ x)^n) := by
  have hh : X^d ∣ bracket l h (fun x => (H * (R x * Γ x) + V x)^n) :=
    (bracket_close (fun x hx => (he _ hx).pow n)).symm.dvd (mono_dvd (hm.power hU hn) hd)
  have hg := Generated.scale P hΓ
  have hb := Generated.scale H hg
  have hc := power_corrected (A := fun x => H * (R x * Γ x))
    (B := fun x => H * (P * Γ x)) (H := V)
    (fun x hx => ((hR x hx).mul_right _).mul_left _) hv (by omega) hh
    (hm.head_power hk (hb.add hV) hn) (hm.head_power hk hb hn)
  simp only [mul_pow H,bracket_mul] at hc
  apply (Close.cancel (A := H^n) (F := bracket l h (fun x => (R x * Γ x)^n))
    (G := 0) (n := d) (by rw [Close,mul_zero,sub_zero]; exact hc)
    (by rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hH,one_pow]; exact one_ne_zero)).dvd
  exact dvd_zero _


end StanleyM3.Disjoint
