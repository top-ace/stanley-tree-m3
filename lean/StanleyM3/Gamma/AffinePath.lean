module
public import StanleyM3.Gamma.ForbiddenWindow

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present CommonUpper K E_eq)

def LinearRows (T : Multiset RTree) (k : ℕ) (f : RTree → R) :=
  ∃ A B : Fr, ∀ z ∈ T, emb (f z) = A+B*emb (label k z)

theorem LinearRows.sum {T : Multiset RTree} {f : ℕ → RTree → R} {S : Finset ℕ}
    (h : ∀ i ∈ S, LinearRows T k (f i)) (C : ℕ → R) :
    LinearRows T k (fun z => ∑ i ∈ S, C i*f i z) := by
  choose! A B he using h
  refine ⟨∑ i ∈ S, emb (C i)*A i,∑ i ∈ S, emb (C i)*B i,fun z hz => ?_⟩
  rw [map_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [map_mul,he i hi z hz,mul_add,mul_assoc]

theorem LinearRows.congr {T : Multiset RTree} {f f' : RTree → R} (h : LinearRows T k f)
    (he : ∀ z ∈ T, f z=f' z) : LinearRows T k f' := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨A,B,fun z hz => by rw [← he z hz,h z hz]⟩

theorem LinearRows.det {T : Multiset RTree} {f : RTree → R} (h : LinearRows T k f)
    {u v z : RTree} (hu : u ∈ T) (hv : v ∈ T) (hz : z ∈ T) :
    (label k u - label k z)*(f v-f z)=(f u-f z)*(label k v-label k z) := by
  obtain ⟨A,B,h⟩ := h
  apply emb_injective
  simp only [map_mul,map_sub,h u hu,h v hv,h z hz]
  ring

def Level (T : Multiset RTree) (k j : ℕ) :=
  ∀ i ≤ j, LinearRows T k (label i)

theorem base_level (g : Data a m s k l h u) : Level (l+h) k k := by
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · exact ⟨0,1,fun z _ => by rw [one_mul,zero_add]⟩
  refine ⟨emb (label i g.base),0,fun z hz => ?_⟩
  rw [zero_mul,add_zero]
  exact congrArg emb (g.failure.prefix i hi z hz g.base (by simp [g.mem]))

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem extend_all : LinearRows (l+h) k (label j) := by
  obtain ⟨A,B,hA⟩ := p.extend.affine
  refine ⟨A,B,fun z hz => ?_⟩
  obtain ⟨i,h|h⟩ := p.all hz
  · rw [← h];exact hA i
  rw [← h,p.same,p.later_label i]
  exact hA i

theorem formula {z : RTree} (hz : z ∈ l+h) :
    slope (a-j) z = ∑ i ∈ range (j+1), K g.base (j-i)*label i z := by
  have hb := p.half
  have ho := g.maximal _ hz
  have hs := p.all_upper.same (show g.base ∈ l+h by simp [g.mem]) hz
      ((g.left _ g.mem).trans ho.symm)
  rw [slope,← E_eq ho,Path.convolution _ (by omega)]
  exact sum_congr rfl fun i _ => by
    rw [hs.K_eq (Nat.sub_le ..) (by rw [g.left _ g.mem];omega)];rfl

theorem slope_linear (hv : Level (l+h) k j) : LinearRows (l+h) k (slope (a-j)) :=
  (LinearRows.sum (f:=label) (fun i hi => hv i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (fun i => K g.base (j-i))).congr (fun _z hz => (p.formula hz).symm)

theorem endpoint_label (he : j=b+k) {z : RTree} (hz : z ∈ l+h) :
    WeightAt (slope (a-j) z - slope (a-j) g.base) k (label k z - label k g.base) := by
  have h₀ : g.base ∈ l+h := by simp [g.mem]
  refine ⟨agree_sub.mpr (common_agree g.toGamma p.all_upper p.half h₀ hz le_rfl),?_⟩
  rw [p.formula hz,p.formula h₀,← sum_sub_distrib,layer_sum,
    sum_eq_single_of_mem k (mem_range.mpr (by have := p.past;omega))]
  · have hc : layer (K g.base (j-k)) 0 = 1 := by
      rw [he,Nat.add_sub_cancel,Path.K_constant,ite_eq_left p.base.present]
    rw [Path.layer_sub,Path.layer_product_pure _ (show Pure k (label k z) from layer_pure ..),
      Path.layer_product_pure _ (show Pure k (label k g.base) from layer_pure ..),
      ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self,hc,one_mul,one_mul]
  intro i _ hi
  rcases lt_or_gt_of_ne hi with hv|hv
  · rw [show label i z=label i g.base from g.failure.prefix i hv z hz _ h₀,sub_self]
    simp [layer]
  rw [Path.layer_sub,Path.layer_product_pure _ (show Pure i (label i z) from layer_pure ..),
    Path.layer_product_pure _ (show Pure i (label i g.base) from layer_pure ..),
    ite_eq_right (by omega),ite_eq_right (by omega),sub_self]

end Gate

end StanleyM3.Gamma
