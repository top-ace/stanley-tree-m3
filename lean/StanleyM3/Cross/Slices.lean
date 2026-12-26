module
public import StanleyM3.Cross.LaterPath

/-! The geometric path formula cut at the older record. Position zero accounts for the root term. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}
variable {q₀ A₀ V₀ V₁ R₁ N N' : ℕ}
variable (f : SpanPair a s c k w H K d₀ h₀ A₀ g D V V₀ V₁ R₁ l h u v x y W₀ P₀ U T)
variable (hn : n < H-g) (hc : Known l h (K+A₀) n)

def slice (x : Fin 3 → RTree) (K N b : ℕ) (i : Fin 3) :=
  if Present (cutAt x K 0) b then
    cutC K x i*cutUpper (cutAt x K) b i*cell (cutP (cutAt (cutAt x K) b)) (N-b) i
  else 0

theorem slice_zero (x : Fin 3 → RTree) (K N : ℕ) (i : Fin 3) :
    slice x K N 0 i=cutC K x i*cell (cutP (cutAt x K)) N i := by
  simp [slice,cutUpper,cell,cutP,cutAt,present_zero]

theorem range_erase (n : ℕ) : (range (n+1)).erase 0=Icc 1 n := by
  ext i
  rw [mem_erase,mem_range,mem_Icc]
  omega

include f hn hc

theorem SpanPair.single_slice (hb : b≤A₀+n) (hp : 0<b) (i : Fin 3) :
    slice x K (A₀+n) b i =
      cutC K x i*geom (piece RTree.Q (cutAt x K i) (A₀+n) b) := by
  rw [slice,piece,cutUpper,ite_eq_right hp.ne']
  by_cases h₀ : Present (cutAt x K 0) b
  · rw [ite_eq_left h₀,ite_eq_left ((f.later_present hn hc hb 0 i).mp h₀),
      map_mul,geom_layer,mul_assoc]
    rfl
  rw [ite_eq_right h₀,ite_eq_right (mt (f.later_present hn hc hb i 0).mp h₀),map_zero,mul_zero]

theorem SpanPair.sliced (i : Fin 3) :
    Close (V₁+R₁+1) (cutE a (K+A₀+n) x i)
      (∑ b ∈ range (A₀+n+1),slice x K (A₀+n) b i) := by
  obtain ⟨ht,hl,hr⟩ := f.after_room hn.le
  have he := geom_close ((f.transfer (f.left_mem i) ht).mono hr)
  have hh : 2*(A₀+n)<(lower (x i) K).order := by rw [f.left_below];exact hl
  rw [marked_lower _ hh,map_mul,map_add,map_sum,geom_layer,mul_add,mul_sum] at he
  rw [← add_sum_erase _ _ (show 0∈range (A₀+n+1) from mem_range.mpr (by omega)),range_erase,
    slice_zero]
  rw [sum_congr (s₁:=Icc 1 (A₀+n)) rfl (g:=fun b =>
    cutC K x i*geom (piece RTree.Q (cutAt x K i) (A₀+n) b))
      (fun b hb => f.single_slice hn hc (mem_Icc.mp hb).2 (mem_Icc.mp hb).1 i)]
  rw [cutE,add_assoc K,← Nat.sub_sub]
  exact he

omit hn hc in
theorem SpanPair.before_slice (hb : b<A₀) :
    Flat D (slice x K (A₀+n) b) := by
  have hu := f.before_gap hb
  intro i t
  rw [slice,slice]
  split
  · next hp =>
    have h₀ := hu hp
    exact Close.of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _)
  exact Close.refl ..

theorem SpanPair.after_slice (ht : t≤n) (hp : Present (cutAt x K 0) (A₀+t)) :
    ∃ A B : Series,A.coeff 0=(if t=n then 1 else 0) ∧ X^D ∣ B ∧
      slice x K (A₀+n) (A₀+t) =
        (fun i => cutC (K+A₀) x i*A)+(fun i => cutC K x i*B) := by
  obtain ⟨A,B,hA,hB,he⟩ := f.later_upper hn hc ht hp
  let Y := cutP (cutAt (cutAt x K) (A₀+t))
  let Z := cell Y (n-t) 0
  have h₀ (i : Fin 3) : cell Y (n-t) i=Z := by
    unfold Z Y
    rw [cell,cell,(f.later_lower hn hc ht hp).coeff (by omega) i 0]
  refine ⟨A*Z,B*Z,?_,dvd_mul_of_dvd_left hB _,?_⟩
  · rw [Obstruction.mul_0,hA,one_mul]
    unfold Z Y
    rw [cell,coeff_C_mul_X_pow]
    by_cases hh : t=n
    · rw [ite_eq_left hh,Nat.sub_eq_zero_of_le hh.ge,ite_eq_left rfl,cutP_zero]
    rw [ite_eq_right hh,ite_eq_right (by omega)]
  funext i
  rw [slice,ite_eq_left hp,he,Nat.add_sub_add_left,Pi.add_apply]
  change (_+_)*cell Y (n-t) i=_
  rw [h₀]
  ring


theorem SpanPair.slice_flat (hb : b≤A₀+n) : Flat V₁ (slice x K (A₀+n) b) := by
  have hu := f.young.order.trans_lt f.young.high
  rcases lt_or_ge b A₀ with hh|hh
  · exact (f.before_slice hh).mono hu.le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hp : Present (cutAt x K 0) (A₀+t)
  · obtain ⟨A,B,_,hB,he⟩ := f.after_slice hn hc (by omega : t≤n) hp
    rw [he]
    intro i j
    exact ((f.young.trunks i j).mul_right _).add
      (Close.of_dvd (dvd_mul_of_dvd_right (mono_dvd hB hu.le) _)
        (dvd_mul_of_dvd_right (mono_dvd hB hu.le) _))
  intro i j
  rw [slice,slice,ite_eq_right hp,ite_eq_right hp]
  exact Close.refl ..

theorem SpanPair.extension_flat : Flat V₁ (cutE a (K+A₀+n) x) := by
  intro i j
  exact ((f.sliced hn hc i).mono (by omega)).trans
    ((Close.sum _ (fun b hb => f.slice_flat hn hc
      (Nat.le_of_lt_succ (mem_range.mp hb)) i j)).trans ((f.sliced hn hc j).symm.mono (by omega)))

theorem SpanPair.dot_sliced (hf : Low3 σ F) :
    Close (σ+(V₁+R₁)+1) (dot3 F (cutE a (K+A₀+n) x))
      (∑ b ∈ range (A₀+n+1),dot3 F (slice x K (A₀+n) b)) := by
  have he := dot_close (Y:=cutE a (K+A₀+n) x)
    (Z:=fun i => ∑ b ∈ range (A₀+n+1),slice x K (A₀+n) b i) hf (f.sliced hn hc)
  rw [show σ+(V₁+R₁)+1=σ+(V₁+R₁+1) by omega]
  apply he.trans
  simp only [dot3,mul_sum]
  rw [sum_comm];exact Close.refl ..

end StanleyM3.Cross
