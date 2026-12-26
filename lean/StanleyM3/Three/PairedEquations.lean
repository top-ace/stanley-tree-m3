module
public import StanleyM3.Three.RemoveQuadratic

/-! Convert signed moment equations to three equations on the
aligned differences. The second factor is used at its left value. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {D : Deck 3 l h} {K : Type} [CommRing K] {f g : RTree → K[X]}

def pairedDiff (D : Deck 3 l h) (f : RTree → K[X]) (ι : Fin 3) :=
  f (D.left ι)-f (D.right ι)

def leftVals (D : Deck 3 l h) (f : RTree → K[X]) (ι : Fin 3) := f (D.left ι)

theorem paired_sum (D : Deck 3 l h) (f : RTree → K[X]) :
    ∑ i, pairedDiff D f i = bracket l h f := by
  rw [bracket,list_sum D.listL,list_sum D.listR,← sum_sub_distrib]
  rfl

theorem paired_unit (D : Deck 3 l h) (hf : X^n ∣ bracket l h f) :
    Against n (pairedDiff D f) (fun _ => 1) := by
  simpa only [Against,one_mul,paired_sum] using hf

theorem paired_equal (hg : ∀ i, g (D.left i) = g (D.right i)) :
    bracket l h (fun x => g x*f x) = ∑ i, leftVals D g i * pairedDiff D f i := by
  rw [← paired_sum D]
  apply sum_congr rfl
  intro i _
  rw [pairedDiff,pairedDiff,leftVals,hg,mul_sub]

theorem paired_moment {U : K[X]} (h₀ : X^n ∣ bracket l h g)
    (hf : ∀ i, X^d ∣ f (D.right i)-U)
    (hg : ∀ i, X^n ∣ X^d * pairedDiff D g i)
    (hh : X^n ∣ bracket l h (fun x => f x*g x)) :
    Against n (pairedDiff D f) (leftVals D g) := by
  have hu : X^n ∣ ∑ i, (f (D.right i)-U)*pairedDiff D g i := by
    apply dvd_sum
    intro i _
    obtain ⟨c,hc⟩ := hf i
    rw [hc,mul_right_comm]
    exact dvd_mul_of_dvd_left (hg i) _
  rw [← paired_sum D] at hh h₀
  have ht := dvd_sub (dvd_sub hh (dvd_mul_of_dvd_right h₀ U)) hu
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib] at ht
  unfold Against
  apply dvd_trans ht
  exact dvd_of_eq (sum_congr rfl fun i _ => by unfold leftVals pairedDiff;ring)

theorem paired_short {U : K[X]} (h₀ : X^n ∣ bracket l h g)
    (hf : ∀ i, X^d ∣ f (D.right i)-U)
    (hg : ∀ i, X^(n-d) ∣ pairedDiff D g i)
    (hh : X^n ∣ bracket l h (fun x => f x*g x)) :
    Against n (pairedDiff D f) (leftVals D g) := by
  refine paired_moment h₀ hf ?_ hh
  intro i
  exact dvd_trans (pow_dvd_pow _ (show n ≤ d+(n-d) by omega))
    (by rw [pow_add];exact mul_dvd_mul (dvd_refl _) (hg i))

end StanleyM3.Three

