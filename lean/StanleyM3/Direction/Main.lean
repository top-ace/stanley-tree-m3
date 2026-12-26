module
public import StanleyM3.Direction.Tail

/-! Lemma direction over the fraction field of the unmodified
multivariate ring. A repeated third mark is allowed.  The linear
coefficient is read after scaling by the least contact loss. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Direction
open Finset Polynomial
open scoped Classical

open RTree M3 Interpolation
open Cross (Opening Controlled PairedMark heights top triangle)
open Pairing (Fr emb)
variable {a m s c k w H r g n : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j b p : Fin m}
variable {A B : R} {L U : Fin m → R}


/-- The order condition on the actual mean, with a common loss g. -/
def Bound (k r g : ℕ) (x y : Fin m → RTree) :=
  ∀ i j,i≠j → t Fr^(heights k x i j-g) ∣ mean r x y i-mean r x y j

theorem contacts_iff : Bound k r g x y ↔ Contacts k r g x y :=
  ⟨fun h i j hij => mean_iff.mp (h i j hij),fun h i j hij => mean_iff.mpr (h i j hij)⟩

theorem cancel_order {F : Type*} [Field F] {a : PowerSeries F}
    (h : t F^n ∣ t F^g*a) : t F^(n-g) ∣ a := by
  by_cases h₀ : g≤n
  · rw [← Nat.add_sub_of_le h₀,pow_add] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ t_nonzero)).mp h
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero];exact one_dvd _

variable (q : Opening a m s c k w H l h u v x y)
include q

theorem improved_bound (hg : 0<g)
    (h : ∀ i j,(nodesAt a k x b i-nodesAt a k x b j)*t Fr ∣
      t Fr^g*(mean r x y i-mean r x y j)) : Bound k r (g-1) x y := by
  intro i j hij
  have he : t Fr^(heights k x i j) ∣ nodesAt a k x b i-nodesAt a k x b j := by
    rw [nodesAt,labels_sub,low_iff];exact (q.top_contact hij).1
  have hh : t Fr^(heights k x i j+1) ∣ t Fr^g*(mean r x y i-mean r x y j) := by
    rw [pow_succ];exact (mul_dvd_mul he (dvd_refl _)).trans (h i j)
  rw [show heights k x i j-(g-1)=heights k x i j+1-g by omega]
  exact cancel_order hh

theorem direction_of_controlled (hr : Controlled a k r g x y) (b : Fin m) :
    ∃ P : S[X],P.natDegree<m ∧
      (∀ i,P.eval (nodesAt a k x b i)=t Fr^g*mean r x y i) ∧
      (0<g → (¬ Bound k r (g-1) x y) →
        red Fr (P.coeff 1)≠0 ∧ ∀ i j,∃ z : S,
          t Fr^g*(mean r x y i-mean r x y j)=
            (image (top a k x i)-image (top a k x j))*z ∧ red Fr z=red Fr (P.coeff 1)) ∧
      (g=0 → (∀ i,M3.slope r (x i)=M3.slope r (y i)) →
        ∀ j,2≤j → t Fr^(a+s+1-w) ∣ P.coeff j) := by
  obtain ⟨P,hP,he⟩ := fit q hr b
  refine ⟨P,hP,he,?_,?_⟩
  · intro hg hmin
    obtain ⟨hl,hv⟩ := accelerate (near q b) he (fun h => hmin (improved_bound q hg h))
    refine ⟨hl,fun i j => ?_⟩
    simpa only [nodesAt,labels_sub,map_sub] using hv i j
  intro hg hp
  subst g
  have hf (i) : P.eval (nodesAt a k x b i)=mean r x y i := by rw [he,pow_zero,one_mul]
  exact high_coefficients q ⟨hr,hp⟩ hP hf

/-- Only the original diagonal and mean-contact assumptions are
required.  Minimality is used solely for the nonzero linear residue. -/
theorem direction (b : Fin m) (hl : k<r) (hu : r≤a)
    (hp : ∀ i,Agree (Cross.orders x y i) (M3.slope r (x i)) (M3.slope r (y i)))
    (hc : Bound k r g x y) :
    ∃ P : S[X],P.natDegree<m ∧
      (∀ i,P.eval (nodesAt a k x b i)=t Fr^g*mean r x y i) ∧
      (0<g → (∀ n<g,¬Bound k r n x y) →
        red Fr (P.coeff 1)≠0 ∧ ∀ i j,∃ z : S,
          t Fr^g*(mean r x y i-mean r x y j)=
            (image (top a k x i)-image (top a k x j))*z ∧ red Fr z=red Fr (P.coeff 1)) ∧
      (g=0 → (∀ i,M3.slope r (x i)=M3.slope r (y i)) →
        ∀ j,2≤j → t Fr^(a+s+1-w) ∣ P.coeff j) := by
  obtain ⟨P,hP,he,hi,hh⟩ := direction_of_controlled q (control q hl hu hp (contacts_iff.mp hc)) b
  exact ⟨P,hP,he,fun hg h => hi hg (h _ (by omega)),hh⟩

theorem paired (hr : PairedMark a k r x y) (b : Fin m) :
    ∃ P : S[X],P.natDegree<m ∧
      (∀ i,P.eval (nodesAt a k x b i)=image (Cross.col r x i)) ∧
      ∀ j,2≤j → t Fr^(a+s+1-w) ∣ P.coeff j := by
  obtain ⟨P,hP,he,_,hh⟩ := direction_of_controlled q hr.toControlled b
  exact ⟨P,hP,fun i => by rw [he,pow_zero,one_mul,mean_eq hr],hh rfl hr.matched⟩

end StanleyM3.Direction
