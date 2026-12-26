module
public import StanleyM3.Cross.TailMoment

@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}
variable {S : Type} [CommRing S] {x y : Fin m → RTree}
variable {A B D G U V T : RTree → S} {p' : S} {N t L : ℕ}

theorem compare_sum (x y : Fin m → RTree) (f g : RTree → S) :
    compareRows x y (fun i => f i+g i)=compareRows x y f+compareRows x y g := by
  rw [compareRows,compareRows,compareRows,sum_add_distrib,sum_add_distrib]
  ring

theorem compare_scale (x y : Fin m → RTree) (f : RTree → S) (c : S) :
    compareRows x y (fun i => c*f i)=c*compareRows x y f := by
  rw [compareRows,compareRows,← mul_sum,← mul_sum,mul_sub]

theorem test_affine (c₀ c₁ c₂ c₃ : S)
    (hm : ∀ q t e : ℕ,q+t+e ≤ L → p' ∣ compareRows x y (tripleMon T U V q e t))
    (hf : ∀ i,G i=c₀+c₁*T i+c₂*U i+c₃*V i)
    (hl : N+q+t+e ≤ L) :
    p' ∣ compareRows x y (fun i => G i^N*tripleMon T U V q e t i) := by
  induction N generalizing q t e with
  | zero =>
    simp only [pow_zero,one_mul]
    exact hm _ _ _ (by omega)
  | succ N ih =>
    have he : (fun i => G i^(N+1)*tripleMon T U V q e t i) =
        (fun i => c₀*(G i^N*tripleMon T U V q e t i) +
          c₁*(G i^N*tripleMon T U V (q+1) e t i) +
          c₂*(G i^N*tripleMon T U V q e (t+1) i) +
          c₃*(G i^N*tripleMon T U V q (e+1) t i)) := by
      funext i
      rw [hf]
      unfold tripleMon
      ring
    rw [he,compare_sum,compare_sum,compare_sum,compare_scale,compare_scale,
      compare_scale,compare_scale]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (ih (by omega)) _)
      (dvd_mul_of_dvd_right (ih (by omega)) _)) (dvd_mul_of_dvd_right (ih (by omega)) _))
      (dvd_mul_of_dvd_right (ih (by omega)) _)


theorem compare_map (x y : Fin m → RTree) (f g r : RTree → R[X])
    (ψ : R[X] →+* S) (q e t : ℕ) :
    ψ (compareRows x y (tripleMon f g r q e t)) =
      compareRows x y (tripleMon (ψ ∘ f) (ψ ∘ g) (ψ ∘ r) q e t) := by
  simp only [compareRows,tripleMon,map_sub,map_sum,map_mul,map_pow,Function.comp_apply]

/-- The two additional columns may carry independent indeterminates.
A map into a larger polynomial ring retains all their coefficients. -/
theorem betamom (g : Mixed a m s c k l h u v) (al : Aligned k l h x y)
    (C₁ : Column a k r H l h) (C₂ : Column a k d J l h)
    (hd : d=r → J=H) (ψ : R[X] →+* S) (Z V : S) (hl : L < m) :
    ψ X ^ ((m-L)*k) ∣ compareRows x y (fun w =>
      (ψ (primary k w)+ Z*ψ (secondary r H w)+V*ψ (secondary d J w))^L) := by
  let z := x ⟨0,by have := g.three;omega⟩
  have hz : z ∈ l+h := Multiset.mem_add.mpr (.inl (al.mem_left _))
  let T' := centeredTail (primary k) z
  let U' := centeredTail (secondary r H) z
  let V' := centeredTail (secondary d J) z
  have hp (q t e : ℕ) (h : q+t+e≤L) :
      ψ X ^ ((m-L)*k) ∣ compareRows x y (tripleMon (ψ ∘ T') (ψ ∘ U') (ψ ∘ V') q e t) := by
    rw [← compare_map,← map_pow]
    exact map_dvd ψ (dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right k (by omega)))
      (g.tail_moment al C₁ C₂ hd hz (lt_of_le_of_lt h hl)))
  let f := fun i => ψ (primary k i)+Z*ψ (secondary r H i)+V*ψ (secondary d J i)
  have he (i) : f i = f z+(-1)*(ψ ∘ T') i+(-Z)*(ψ ∘ U') i+(-V)*(ψ ∘ V') i := by
    simp only [f,T',U',V',Function.comp_apply,centeredTail,map_sub]
    ring
  simpa only [tripleMon,pow_zero,mul_one] using
    test_affine (N:=L) (q:=0) (t:=0) (e:=0) (f z) (-1) (-Z) (-V) hp he (by omega)

end StanleyM3.Cross
