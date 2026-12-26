module
public import StanleyM3.Disjoint.Extremes

/-! Unified first differences on paired slots. In a matched residue
configuration these are tangent derivatives. In a disjoint configuration
they are finite differences between the two points in each slot. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}

structure Form where
  dir : V
  offset : ℚ

def val (F : Form) (x : V) := det F.dir x + F.offset
def line (x d : V) : Form := ⟨d,-det d x⟩
def scalar (b : ℚ) : Form := ⟨0,b⟩
def along (d : V) : Form := ⟨(d.2,-d.1),0⟩

theorem val_line (x d y : V) : val (line x d) y = det d (y-x) := by
  simp [val,line,sub_eq_add_neg]
theorem val_along (d x : V) : val (along d) x = dot d x := by
  simp [val,along,det,dot]; ring
theorem val_scalar (b : ℚ) (x : V) : val (scalar b) x = b := by simp [val,scalar]
theorem val_add (F : Form) (x y : V) (t : ℚ) :
    val F (x+t • y) = val F x + t * det F.dir y := by simp [val]; ring

def out (t : List Form) (x : V) := (t.map fun F => val F x).prod

def shift (x y u : V) : List Form → ℚ
  | [] => 0
  | F::t => det F.dir u * out t y + val F x * shift x y u t

variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}

@[simp] theorem out_nil (x : V) : out [] x = 1 := by simp [out]
@[simp] theorem out_cons (F : Form) (t : List Form) (x : V) :
    out (F::t) x = val F x * out t x := by simp [out]

theorem out_append (s t : List Form) (x : V) :
    out (s++t) x = out s x * out t x := by simp [out]

theorem shift_append (s t : List Form) (x y u : V) :
    shift x y u (s++t) = shift x y u s * out t y + out s x * shift x y u t := by
  induction s with
  | nil => simp [shift]
  | cons F s ih =>
    rw [List.cons_append,shift,shift,ih,out_append,out_cons]
    ring

theorem shift_gap (he : y = x + a • u) (s : List Form) :
    out s y = out s x + a * shift x y u s := by
  induction s with
  | nil => simp [shift]
  | cons F s ih =>
    have hv : val F y = val F x + a * det F.dir u := by rw [he,val_add]
    rw [out_cons,out_cons,hv,shift,ih]
    ring

def Vanish (x y u : V) (t : List Form) :=
  out t x=0 ∧ out t y=0 ∧ shift x y u t=0

theorem Vanish.insert (h : Vanish x y u t) (F : Form) :
    Vanish x y u (F::t) := by
  simp [Vanish,shift,h.1,h.2.1,h.2.2]

theorem Vanish.append (h : Vanish x y u s) (t : List Form) :
    Vanish x y u (s++t) := by
  simp [Vanish,out_append,shift_append,h.1,h.2.1,h.2.2]

theorem vanishes (hF : val F x=0) (hF' : val F y=0) (hd : det F.dir u=0) (hf : F ∈ s) :
    Vanish x y u s := by
  induction s with
  | nil => simp at hf
  | cons G s ih =>
    rcases List.mem_cons.mp hf with rfl|hf
    · simp [Vanish,shift,hF,hF',hd]
    exact (ih hf).insert G

theorem out_ne (h : ∀ F ∈ s, val F x ≠ 0) : out s x ≠ 0 := by
  induction s with
  | nil => simp
  | cons F s ih =>
    rw [out_cons]
    exact mul_ne_zero (h _ (by simp)) (ih fun G hg => h _ (by simp [hg]))

def Jet (A B U : Fin m → V) :=
  ∀ s : List Form, s.length < m → ∑ i, shift (A i) (B i) (U i) s = 0

theorem Jet.values (h : Jet A B U) (gap : ∀ i, B i=A i+a • U i)
    (ht : t.length < m) : ∑ i, out t (A i) = ∑ i, out t (B i) := by
  have he (i) := shift_gap (gap i) t
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,h t ht,mul_zero,add_zero]

theorem Jet.linear (h : Jet A B U) (hm : 1 < m) (d : V) :
    ∑ i, det d (U i) = 0 := by
  simpa [shift,line] using h [line 0 d] (by simpa using hm)

theorem det_sum {ι : Type} (s : Finset ι) (f : ι → V) (d : V) :
    det d (∑ i ∈ s, f i) = ∑ i ∈ s, det d (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,det_add,ih]

theorem Jet.sum_eq (h : Jet A B U) (hm : 1 < m) (gap : ∀ i, B i=A i+a • U i) :
    ∑ i, A i = ∑ i, B i := by
  have hz : ∑ i, U i = 0 := by
    apply basis_zero (x := (1,0)) (y := (0,1)) (by simp [det])
    · rw [det_sum,h.linear hm]
    rw [det_sum,h.linear hm]
  simp_rw [gap,Finset.sum_add_distrib,← Finset.smul_sum,hz,smul_zero,add_zero]

end StanleyM3.Disjoint.Plot
