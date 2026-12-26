module
public import StanleyM3.Disjoint.Tilt
public import StanleyM3.Disjoint.Opposite

/-! A simultaneous rational specialization preserves all pair
contacts under consideration and all possible opposite sums. The
extra rational parameter keeps two earlier columns independent. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ} {f g h₀ : RTree → Series} {u₀ v₀ : ℚ}

theorem avoid_poly (S : Finset ℚ[X]) :
    ∃ u : ℚ, ∀ P ∈ S, P ≠ 0 → P.eval u ≠ 0 := by
  let T := S.erase 0
  have hp : ∏ P ∈ T, P ≠ 0 := prod_ne_zero_iff.mpr fun P h => (mem_erase.mp h).1
  by_contra! hh
  apply hp
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ Set.infinite_univ
  intro u _
  obtain ⟨P,hP,hne,he⟩ := hh u
  change eval u _ = eval u _
  rw [eval_zero,eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hne,hP⟩) he

abbrev Atom := ℚ[X] × ℚ[X] × ℚ[X]
def readAtom (u v : ℚ) (A : Atom) : Plot.V :=
  (A.1.eval u,A.2.1.eval u + v * A.2.2.eval u)

theorem read_add (A B : Atom) (u v : ℚ) :
    readAtom u v (A+B) = readAtom u v A + readAtom u v B := by
  ext <;> simp [readAtom]; ring

theorem read_sub (A B : Atom) (u v : ℚ) :
    readAtom u v (A-B) = readAtom u v A - readAtom u v B := by
  ext <;> simp [readAtom]; ring

theorem pick (S : Finset Atom) : ∃ u v : ℚ, ∀ A ∈ S, readAtom u v A = 0 → A = 0 := by
  obtain ⟨u,hu⟩ := avoid_poly (S.image Prod.fst ∪ S.image (fun A => A.2.1) ∪
    S.image (fun A => A.2.2))
  let Q (A : Atom) : ℚ[X] := C (A.2.1.eval u) + X*C (A.2.2.eval u)
  obtain ⟨v,hv⟩ := avoid_poly (S.image Q)
  refine ⟨u,v,fun A hA he => ?_⟩
  have hh : Q A = 0 := by
    by_contra hn
    apply hv _ (mem_image.mpr ⟨A,hA,rfl⟩) hn
    unfold Q
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
    exact congrArg Prod.snd he
  have h₀ : A.2.1.eval u = 0 := by simpa [Q] using congrArg (eval 0) hh
  have h₁ : A.2.2.eval u = 0 := by simpa [Q,h₀] using congrArg (eval 1) hh
  exact Prod.ext (by_contra fun hn => hu _ (mem_union_left _ (mem_union_left _
    (mem_image.mpr ⟨A,hA,rfl⟩))) hn (congrArg Prod.fst he)) (Prod.ext
    (by_contra fun hn => hu _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨A,hA,rfl⟩))) hn h₀) (by_contra fun hn => hu _ (mem_union_right _
        (mem_image.mpr ⟨A,hA,rfl⟩)) hn h₁))

def atom (f g h : RTree → Series) (x : RTree) (i : ℕ) : Atom :=
  ((f x).coeff i,(g x).coeff i,(h x).coeff i)

def spot (f g h : RTree → Series) (u v : ℚ) (x : RTree) : Plot.Path2 :=
  ((f x).map (evalRingHom u),(g x).map (evalRingHom u) + C v * (h x).map (evalRingHom u))

theorem spot_coeff (x : RTree) (i : ℕ) :
    Plot.coord (spot f g h₀ u₀ v₀ x) i = readAtom u₀ v₀ (atom f g h₀ x i) := by
  simp [Plot.coord,spot,readAtom,atom,coeff_C_mul]

def sample (t : Multiset RTree) (k : ℕ) (f g h : RTree → Series) : Finset Atom :=
  insert 0 (((t.toFinset ×ˢ range k).image (fun p => atom f g h p.1 p.2)) ∪
    ((t.toFinset ×ˢ range k).image (fun p => ((f p.1).coeff p.2,0,0))))

theorem mem_sample {t : Multiset RTree} (hx : x ∈ t) (hi : i < k) :
    atom f g h₀ x i ∈ sample t k f g h₀ :=
  mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨Multiset.mem_toFinset.mpr hx,
    mem_range.mpr hi⟩,rfl⟩))

def Accurate (t : Multiset RTree) (k : ℕ) (f g h : RTree → Series) (u v : ℚ) :=
  ∀ A ∈ sample t k f g h, ∀ B ∈ sample t k f g h, ∀ C ∈ sample t k f g h,
    ∀ D ∈ sample t k f g h, readAtom u v A + readAtom u v B =
      readAtom u v C + readAtom u v D → A+B=C+D

theorem accurate (t : Multiset RTree) (k : ℕ) (f g h : RTree → Series) :
    ∃ u v, Accurate t k f g h u v := by
  let S := sample t k f g h
  let T := (S ×ˢ S).image (fun p => p.1+p.2)
  obtain ⟨u,v,hv⟩ := pick ((T ×ˢ T).image (fun p => p.1-p.2))
  refine ⟨u,v,fun A hA B hB C hC D hD he => sub_eq_zero.mp (hv _ ?_ ?_)⟩
  · refine mem_image.mpr ⟨(A+B,C+D),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩
    exact mem_image.mpr ⟨(C,D),mem_product.mpr ⟨hC,hD⟩,rfl⟩
  rw [read_sub,read_add,read_add,he,sub_self]


namespace Accurate
variable {t₀ : Multiset RTree} (ha : Accurate t₀ k f g h₀ u₀ v₀)
include ha

theorem first (hx : x ∈ t₀) (hy : y ∈ t₀) (hi : i<k)
    (he : (Plot.coord (spot f g h₀ u₀ v₀ x) i).1 = (Plot.coord (spot f g h₀ u₀ v₀ y) i).1) :
    (f x).coeff i = (f y).coeff i := by
  have hh (z) (hz : z ∈ t₀) : ((f z).coeff i,0,0) ∈ sample t₀ k f g h₀ :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(z,i),mem_product.mpr
      ⟨Multiset.mem_toFinset.mpr hz,mem_range.mpr hi⟩,rfl⟩))
  have hz : (0 : Atom) ∈ sample t₀ k f g h₀ := mem_insert_self ..
  rw [spot_coeff,spot_coeff] at he
  exact congrArg Prod.fst (add_right_cancel (ha _ (hh x hx) _ hz _ (hh y hy) _ hz
    (congrArg (· + _) (Prod.ext he rfl))))

theorem pair (hx : x ∈ t₀) (hy : y ∈ t₀) (hi : i<k)
    (he : Plot.coord (spot f g h₀ u₀ v₀ x) i = Plot.coord (spot f g h₀ u₀ v₀ y) i) :
    atom f g h₀ x i = atom f g h₀ y i := by
  rw [spot_coeff,spot_coeff] at he
  have hz : (0 : Atom) ∈ sample t₀ k f g h₀ := mem_insert_self ..
  exact add_right_cancel (ha _ (mem_sample hx hi) _ hz _ (mem_sample hy hi) _ hz
    (congrArg (· + _) he))

theorem near (hx : x ∈ t₀) (hy : y ∈ t₀) (hn : n ≤ k)
    (he : Plot.Near n (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y)) :
    Close n (f x) (f y) ∧ Close n (g x) (g y) ∧ Close n (h₀ x) (h₀ y) := by
  have hh i (hi : i<n) := ha.pair hx hy (hi.trans_le hn) (he _ hi)
  exact ⟨Close.of_coeff (fun _ hi => congrArg Prod.fst (hh _ hi)),
    Close.of_coeff (fun _ hi => congrArg (fun p => p.2.1) (hh _ hi)),
    Close.of_coeff (fun _ hi => congrArg (fun p => p.2.2) (hh _ hi))⟩

theorem four {w z : RTree} (hx : x ∈ t₀) (hy : y ∈ t₀) (hz : z ∈ t₀) (hw : w ∈ t₀)
    (hn : n ≤ k) (he : Plot.Near n
      (spot f g h₀ u₀ v₀ x + spot f g h₀ u₀ v₀ y)
      (spot f g h₀ u₀ v₀ z + spot f g h₀ u₀ v₀ w)) :
    Close n (f x+f y) (f z+f w) ∧ Close n (g x+g y) (g z+g w) ∧
      Close n (h₀ x+h₀ y) (h₀ z+h₀ w) := by
  have hh (i) (hi : i<n) : atom f g h₀ x i + atom f g h₀ y i =
      atom f g h₀ z i + atom f g h₀ w i := by
    have h := he _ hi
    have hk := hi.trans_le hn
    rw [Plot.coord_add,Plot.coord_add,spot_coeff,spot_coeff,spot_coeff,spot_coeff] at h
    exact ha _ (mem_sample hx hk) _ (mem_sample hy hk) _ (mem_sample hz hk)
      _ (mem_sample hw hk) h
  refine ⟨Close.of_coeff ?_,Close.of_coeff ?_,Close.of_coeff ?_⟩
  · intro i hi;rw [coeff_add,coeff_add];exact congrArg Prod.fst (hh i hi)
  · intro i hi;rw [coeff_add,coeff_add];exact congrArg (fun p => p.2.1) (hh i hi)
  intro i hi;rw [coeff_add,coeff_add];exact congrArg (fun p => p.2.2) (hh i hi)

end Accurate

end StanleyM3.Disjoint
