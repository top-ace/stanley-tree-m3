module
public import StanleyM3.Three.PairTests

/-! When the correction agrees within pairs, each new slope is the
product of a paired value and the recovered path to the required order. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}

variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}

open Finset

variable {Y L : RTree → Series}

def localNames (P : Record q) (e : ℕ) (D : Deck 3 l h) (ι : Fin 3) :=
  curves P e D ι - P.defect e (D.left ι)

abbrev recover (P : Record q) (e : ℕ) (L : RTree → Series) :=
  ∀ x ∈ l+h, Close (P.d+e) (L x) (P.L x)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

omit T in
theorem name_close (ι : Fin 3) : Close e (localNames P e D ι) (curves P e D ι) := by
  rw [Close,localNames,sub_right_comm,sub_self,zero_sub,dvd_neg,Record.defect]
  split
  · exact dvd_mul_left _ _
  exact dvd_zero _

theorem path_product (hsa : SameAt P e D.left D.right) (hc : recover P e L) (ι : Fin 3) :
    Close (P.d+e) (deriv r (D.left ι)) (localNames P e D ι * L (D.left ι)) ∧
    Close (P.d+e) (deriv r (D.right ι)) (localNames P e D ι * L (D.right ι)) := by
  have hd : P.defect e (D.right ι) = P.defect e (D.left ι) := by
    unfold Record.defect
    split
    · rename_i he;rw [hsa he]
    rfl
  have hl := T.index.left_all ι
  have hr := T.index.right_all ι
  rw [T.subsequent hl,T.subsequent hr,mul_comm (localNames _ _ _ ι) (L (D.left ι)),
    mul_comm (localNames _ _ _ ι) (L (D.right ι))]
  have hv := P.corrected_transfer hr T.room.outer
  rw [T.same_name,hd] at hv
  exact ⟨(P.corrected_transfer hl T.room.outer).trans ((hc _ hl).symm.mul_right _),
    hv.trans ((hc _ hr).symm.mul_right _)⟩

theorem path_center (hc : recover P e L) (ι : Fin 3) :
    Close (b₀ ι) (L (D.left ι)) (L (D.right ι)) ∧
      (L (D.left ι)-L (D.right ι)).coeff (b₀ ι) ≠ 0 := by
  have ht := T.old ι
  have := ht.high
  have hv := (hc _ (T.index.right_all ι)).sub (hc _ (T.index.left_all ι))
  refine ⟨Close.symm ((hv.mono (by omega)).dvd (ht.L_close T.trail)),?_⟩
  rw [← neg_sub,coeff_neg,neg_ne_zero,hv.coeff (by omega),ht.L_head T.trail]
  exact ht.hit

theorem path_criterion (hsa : SameAt P e D.left D.right) (hc : recover P e L) :
    Criterion P.d e w D.left D.right (localNames P e D) L (deriv r) := by
  obtain ⟨hin,hr⟩ := reach_congr T.injective T.short (name_close (P:=P) (e:=e) (D:=D))
  have hp := P.positive.trans P.geo_lt
  have hL (x) (hx : x ∈ l+h) := ((hc _ hx).coeff (by omega : 0<P.d+e)).trans (path_zero ..)
  refine ⟨by decide,hin,fun i j => by rw [hr];exact (T.short _ _).le,
    fun i => ⟨hL _ (T.index.left_all i),hL _ (T.index.right_all i)⟩,T.path_product hsa hc,
    fun i => ⟨b₀ i,by have := (T.old i).high;omega,by rw [hr];exact T.total i,
      T.path_center hc i⟩⟩

end TripleFrame

end StanleyM3.Three

