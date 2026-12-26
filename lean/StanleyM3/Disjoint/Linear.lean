module
public import StanleyM3.Disjoint.GeoMoments

/-! Moments of arbitrary integral affine combinations. The coefficient
ring may itself contain a polynomial cost parameter. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
variable {K : Type} [CommRing K] {ι : Type}
variable {l h t : Multiset RTree} {n m k : ℕ}
variable {A : RTree → K} {S : Finset ι} {B : ι → RTree → K} {F G : RTree → K}

inductive Generated (t : Multiset RTree) (A : RTree → K) (S : Finset ι) (B : ι → RTree → K) :
    (RTree → K) → Prop
  | base : Generated t A S B A
  | one : Generated t A S B (fun _ => 1)
  | slope (i : ι) (hi : i ∈ S) : Generated t A S B (B i)
  | scale (c : K) {F : RTree → K} (hf : Generated t A S B F) : Generated t A S B (fun x => c * F x)
  | add {F G : RTree → K} (hf : Generated t A S B F) (hg : Generated t A S B G) :
      Generated t A S B (fun x => F x + G x)
  | congr {F G : RTree → K} (hf : Generated t A S B F) (he : ∀ x ∈ t, F x = G x) : Generated t A S B G

theorem Generated.const (c : K) : Generated t A S B (fun _ => c) :=
  (Generated.scale c Generated.one).congr fun _ _ => mul_one _

theorem Generated.sub (hf : Generated t A S B F) (hg : Generated t A S B G) :
    Generated t A S B (fun x => F x - G x) :=
  (hf.add (Generated.scale (-1) hg)).congr fun _ _ => by ring

theorem Generated.difference (hf : Generated t A S B F)
    (he : ∀ x ∈ t, ∀ y ∈ t, G x - G y = F x - F y) (hz : ∃ z, z ∈ t) :
    Generated t A S B G := by
  obtain ⟨z,hz⟩ := hz
  exact (hf.add (Generated.const (G z - F z))).congr fun x hx => by
    linear_combination -(he _ hx _ hz)

def Moment (l h : Multiset RTree) (m : ℕ) (A : RTree → K) (S : Finset ι)
    (B : ι → RTree → K) (J : Ideal K) :=
  ∀ (js : List ι), (∀ j ∈ js, j ∈ S) → ∀ n, js.length+n < m →
    bracket l h (fun x => (js.map fun j => B j x).prod * A x ^ n) ∈ J

def applyList {ι : Type} (B : ι → RTree → K) (js : List ι) (x : RTree) :=
  (js.map fun j => B j x).prod

theorem bracket_add (l h : Multiset RTree) (f g : RTree → K) :
    bracket l h (fun x => f x + g x) = bracket l h f + bracket l h g := by
  rw [bracket,Multiset.sum_map_add,Multiset.sum_map_add,bracket,bracket]
  ring

variable {J : Ideal K}

theorem Moment.all (hm : Moment l h m A S B J)
    (fs : List (RTree → K)) (hs : ∀ f ∈ fs, Generated (l+h) A S B f)
    (js : List ι) (hj : ∀ j ∈ js, j ∈ S) (n : ℕ) (hn : fs.length+js.length+n < m) :
    bracket l h (fun x => (fs.map fun f => f x).prod * (applyList B js x * A x ^ n)) ∈ J := by
  induction fs generalizing js n with
  | nil => simpa [applyList] using hm js hj n (by simpa using hn)
  | cons f fs ih =>
    have hfs := ih (fun g hg => hs g (by simp [hg]))
    have hf := hs f (by simp)
    rw [List.length_cons] at hn
    clear ih hs
    simp only [List.map_cons,List.prod_cons]
    induction hf with
    | base =>
      have hh := hfs js hj (n+1) (by omega)
      convert hh using 1
      exact bracket_eq fun _ _ => by ring
    | one => simpa only [one_mul] using hfs js hj n (by omega)
    | slope i hi =>
      have hh := hfs (i::js) (by simpa [hi] using hj) n (by rw [List.length_cons]; omega)
      convert hh using 1
      exact bracket_eq fun _ _ => by simp only [applyList,List.map_cons,List.prod_cons]; ring
    | scale c _ ih =>
      convert J.mul_mem_left c ih using 1
      rw [← bracket_mul]
      exact bracket_eq fun _ _ => by ring
    | add _ _ ih₁ ih₂ =>
      convert J.add_mem ih₁ ih₂ using 1
      rw [← bracket_add]
      exact bracket_eq fun _ _ => by ring
    | congr _ he ih =>
      convert ih using 1
      exact bracket_eq fun x hx => by rw [he x hx]

theorem Moment.list (hm : Moment l h m A S B J)
    (fs : List (RTree → K)) (hs : ∀ f ∈ fs, Generated (l+h) A S B f)
    (hn : fs.length < m) : bracket l h (fun x => (fs.map fun f => f x).prod) ∈ J := by
  simpa [applyList] using hm.all fs hs [] (by simp) 0 (by simpa using hn)

theorem Moment.power (hm : Moment l h m A S B J) (hf : Generated (l+h) A S B F)
    (hn : n < m) : bracket l h (fun x => F x ^ n) ∈ J := by
  have he := hm.list (List.replicate n F) (by
    intro f h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact hf) (by simpa using hn)
  simpa using he


variable {A : RTree → K[X]} {B : ι → RTree → K[X]} {F : RTree → K[X]}

theorem Joint.moment (hm : Joint l h k m A S B) :
    Moment l h m A S B (Ideal.span ({X^k} : Set K[X])) :=
  fun _ hs _ hj => Ideal.mem_span_singleton.mpr (hm _ hs _ hj)

theorem Joint.power (hm : Joint l h k m A S B) (hf : Generated (l+h) A S B F)
    (hn : n < m) : X^k ∣ bracket l h (fun x => F x ^ n) :=
  Ideal.mem_span_singleton.mp (hm.moment.power hf hn)

def headMap (K : Type) [CommRing K] : K[X] →+* K[X] := C.comp (evalRingHom 0)

theorem headMap_eq (F : K[X]) : headMap K F = C (F.coeff 0) := by
  rw [headMap,RingHom.comp_apply,coe_evalRingHom,coeff_zero_eq_eval_zero]

theorem Joint.head (hm : Joint l h k m A S B) (hk : 0 < k) :
    Moment l h m (fun x => C ((A x).coeff 0)) S (fun i x => C ((B i x).coeff 0)) ⊥ := by
  intro js hs j hj
  have hz := X_pow_dvd_iff.mp (hm js hs j hj) 0 hk
  have he : headMap K (bracket l h (fun x => (js.map fun i => B i x).prod * A x^j)) = 0 := by
    rw [headMap_eq,hz,map_zero]
  rw [bracket_map] at he
  simp only [map_mul,map_list_prod,List.map_map,Function.comp_def,map_pow,headMap_eq] at he
  exact Ideal.mem_bot.mpr he

def Head (K : Type) [CommRing K] (F : RTree → K[X]) := fun x => C ((F x).coeff 0)

theorem Joint.head_power (hm : Joint l h k m A S B) (hk : 0 < k)
    (hf : Generated (l+h) (Head K A) S (fun i => Head K (B i)) F)
    (hn : n < m) : bracket l h (fun x => F x ^ n) = 0 :=
  Ideal.mem_bot.mp ((hm.head hk).power hf hn)


end StanleyM3.Disjoint
