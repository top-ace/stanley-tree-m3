module
public import StanleyM3.Scaled.NetworkRow
public import StanleyM3.Track.Rescale

/-! Lemma scaled in the rational network, with an automatic version
where the off-diagonal contact condition follows by raising the window.
The general formal-series statement is Scaled.scaled. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Scaled
open Polynomial Finset Interpolation
open Many (T Network Van Tests moments edge delta)
open scoped Classical
variable {m k d e u c n w W : ℕ} {A A' E B B' Z J M : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {b i j : Fin m}


def mean (A A' : Fin m → T) (i : Fin m) := C (1/2 : ℚ)*(A i+A' i)

theorem mean_eq (A A' : Fin m → T) (i : Fin m) :
    mean A A' i+mean A A' i=A i+A' i := by
  rw [mean,← add_mul,← map_add,show (1/2 : ℚ)+1/2=1 by norm_num,map_one,one_mul]

theorem uniform (hD : ∀ i,Van n (A i-A' i))
    (hM : ∀ i,Van n (mean A A' i-mean A A' b)) (i j : Fin m) :
    Van n (A i-A' j) := by
  apply Van.nat (l:=2) _ (by decide)
  convert ((((hM i).trans (hM j).symm).left 2).add (hD i)).add (hD j) using 1
  push_cast
  linear_combination -(mean_eq A A' i) + mean_eq A A' j

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem network_scaled (hc : 0<c) (hck : c≤k)
    (hD : ∀ i,Van (u+c) (A i-A' i))
    (hM : ∀ i,Van (u+c) (mean A A' i-mean A A' b))
    (hX : ∀ j,b≠j → Van (ρ b j+c) (A b-A' j)) :
    Conclusion (rows E) (rows A) (rows A') (rows (mean A A')) b u c w := by
  refine scaled hc (distinct q) (height q b) ?_ ?_ ?_
    (fun _ hj => cross q hj (hX _ hj)) (network_window q b hck _) (network_leading q b)
  · intro i;rw [rows,rows,← map_sub,embed_low];exact hD _
  · intro i;rw [rows,rows,rows,← map_add,mean_eq,map_add]
  intro i;rw [rows,rows,← map_sub,embed_low];exact hM _

theorem automatic (hc : 0<c) (hck : c≤k)
    (hD : ∀ i,Van (u+c) (A i-A' i))
    (hM : ∀ i,Van (u+c) (mean A A' i-mean A A' b)) :
    Conclusion (rows E) (rows A) (rows A') (rows (mean A A')) b u c w :=
  network_scaled q hc hck hD hM (Track.raised q hck (uniform hD hM) b)

end StanleyM3.Scaled
