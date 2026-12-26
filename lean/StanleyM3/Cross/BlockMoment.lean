module
public import StanleyM3.Cross.Balanced

/-! Replace the two slope columns by one up to the precision k−H.
The remaining identities are ordinary weighted moments in the paired nodes. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

def spread (x y : Fin m → RTree) (f : RTree → R) (i : Fin m) := f (x i) - f (y i)
def both (x y : Fin m → RTree) (f : RTree → R) (i : Fin m) := f (x i) + f (y i)

def Tcol (x : Fin m → RTree) (b : Fin m) := centered (x b).Q
def Bcol (x : Fin m → RTree) (b : Fin m) (r : ℕ) := grad (x b) r

theorem col_low (g : Column a k r J l h) {z v : RTree} (hz : z ∈ l+h) (hv : v ∈ l+h) :
    Agree J (grad z r v) 0 := agree_sub.mpr (g.agree z hz v hv)

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.T_low (b : Fin m) (i : Fin m) :
    Agree k (Tcol x b (x i)) 0 ∧ Agree k (Tcol x b (y i)) 0 :=
  ⟨(weight_center z.toOpening b (z.left_mem i)).low,
    (weight_center z.toOpening b (z.right_mem i)).low⟩

theorem Alternate.T_start (b : Fin m) (i : Fin m) : Starts k (spread x y (Tcol x b) i) := by
  have he := (weight_center z.toOpening b (z.left_mem i)).sub
    (weight_center z.toOpening b (z.right_mem i))
  rw [sub_sub_sub_cancel_left] at he
  exact ⟨he.low,he.value.trans_ne (sub_ne_zero.mpr (z.different i))⟩

theorem Alternate.T_value (b : Fin m) (i : Fin m) :
    layer (spread x y (Tcol x b) i) k = jump k x y i := by
  have he := (weight_center z.toOpening b (z.left_mem i)).sub
    (weight_center z.toOpening b (z.right_mem i))
  rw [sub_sub_sub_cancel_left] at he
  exact he.value

theorem Alternate.T_sum (b : Fin m) (i : Fin m) :
    Agree k (both x y (Tcol x b) i) 0 := (z.T_low b i).1.vanish_add (z.T_low b i).2

theorem Alternate.B_low (b i : Fin m) (g : Column a k r J l h) :
    Agree J (spread x y (Bcol x b r) i) 0 ∧ Agree J (both x y (Bcol x b r) i) 0 := by
  have hl := col_low g (z.left_mem b) (z.left_mem i)
  have hr := col_low g (z.left_mem b) (z.right_mem i)
  exact ⟨by simpa only [spread,Bcol,sub_zero] using hl.sub hr,hl.vanish_add hr⟩

theorem Alternate.node_close (b i : Fin m) (j : ℕ) :
    Agree (j*H+(k-H)) ((nodeAt a k x b i)^j) (grad (x b) (a-k) (y i)^j) := by
  have hh := z.hlt
  apply precise_pow _ (z.nodes_at b i).low (z.grad_at b (z.right_mem i)).low
  rw [← agree_sub,z.node_pair,Nat.add_sub_cancel' hh.le]
  exact (z.jump_start i).1

theorem Alternate.balanced (b : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H)
    (n t : ℕ) :
    Bal H (n*k+t*J+(k-H)) (n+t) (nodeAt a k x b)
      (spread x y (fun i => Tcol x b i^n * Bcol x b r i ^t)) := by
  intro j hj
  have h₁ := moments z.toMixed z.paired z.initial_column g h₀ (z.left_order b)
    (q:=n) (e:=t) (t:=j) (by omega)
  rw [sumDiff,← sum_sub_distrib] at h₁
  have hh := Nat.le_mul_of_pos_left k (show 0 < m-(n+j+t) by omega)
  refine Agree.trans (G:=∑ i, (centered (x b).Q (x i)^n *
      (grad (x b) r (x i)^t * grad (x b) (a-k) (x i)^j) -
      centered (x b).Q (y i)^n * (grad (x b) r (y i)^t * grad (x b) (a-k) (y i)^j)))
    (agree_sum ?_) (h₁.mono (by omega))
  intro i _
  have ht := ((z.T_low b i).2.pow_zero n).vanish_mul
    ((col_low g (z.left_mem b) (z.right_mem i)).pow_zero t)
  have hp := ht.vanish_mul (agree_sub.mpr (z.node_close b i j))
  rw [show n*k+t*J+(j*H+(k-H))=n*k+t*J+(k-H)+j*H by omega] at hp
  rw [← agree_sub]
  convert hp.vanish_neg using 1
  unfold spread Tcol Bcol nodeAt
  ring

theorem Alternate.bal_T (b : Fin m) :
    Bal H (k+(k-H)) 1 (nodeAt a k x b) (spread x y (Tcol x b)) := by
  simpa using z.balanced b z.initial_column (fun _ => rfl) 1 0

theorem Alternate.bal_B (b : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Bal H (J+(k-H)) 1 (nodeAt a k x b) (spread x y (Bcol x b r)) := by
  simpa using z.balanced b g h₀ 0 1

theorem Alternate.bal_TT (b : Fin m) :
    Bal H (k+k+(k-H)) 2 (nodeAt a k x b)
      (fun i => spread x y (Tcol x b) i * both x y (Tcol x b) i) := by
  have he := z.balanced b z.initial_column (fun _ => rfl) 2 0
  simp only [pow_zero,mul_one,zero_mul,add_zero,two_mul] at he
  convert he using 1
  funext i
  unfold spread both
  ring

theorem Alternate.bal_TB (b : Fin m) (g : Column a k r J l h) (h₀ : r=a-k → J=H) :
    Bal H (k+J+(k-H)) 2 (nodeAt a k x b)
      (fun i => spread x y (Tcol x b) i * both x y (Bcol x b r) i +
        spread x y (Bcol x b r) i * both x y (Tcol x b) i) := by
  have he := z.balanced b g h₀ 1 1
  simp only [pow_one,one_mul] at he
  convert he.add he using 1
  funext i
  unfold spread both
  ring

end StanleyM3.Cross
