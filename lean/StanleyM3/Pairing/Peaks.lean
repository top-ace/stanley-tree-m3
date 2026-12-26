module
public import StanleyM3.Pairing.Prefix

/-! Sharp upper weights for the product and the elementary selections. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem layer_peak (hA : (wt A).natDegree ≤ i) (hB : (wt B).natDegree ≤ j) :
    layer (A*B) (i+j) = layer A i*layer B j := by
  rw [layer,map_mul,coeff_mul,Finset.sum_eq_single_of_mem (i,j) (by simp)]
  · rfl
  rintro ⟨b,c⟩ hb hne
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hb hne
  by_cases hi : i < b
  · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt hi),zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (hB.trans_lt (show j < c by omega)),mul_zero]

theorem sel_peak (hf : ∀ z ∈ l, (wt (f z)).natDegree ≤ L) (j : ℕ) :
    layer (sel f l j) (j*L) = sel (fun z => layer (f z) L) l j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    rw [sel,sel,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · next h => subst j; simp [layer]
    simp [layer]
  | @cons z l ih =>
    have ht : ∀ y ∈ l, (wt (f y)).natDegree ≤ L := fun y hy =>
      hf y (Multiset.mem_cons_of_mem hy)
    cases j with
    | zero => simp [sel_zero,layer]
    | succ j =>
      rw [sel_cons,sel_cons,Connected.layer_add,ih ht]
      rw [Nat.succ_mul,Nat.add_comm (j*L),layer_peak (hf _ (by simp)) (sel_bound ht _),ih ht]

theorem sel_scale (f : RTree → R) (l : Multiset RTree) (A : R) (j : ℕ) :
    sel (fun z => A * f z) l j = A^j * sel f l j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    rw [sel,sel,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · next h => subst j; simp
    simp
  | cons z l ih =>
    cases j with
    | zero => simp [sel_zero]
    | succ j =>
      rw [sel_cons,sel_cons,ih,ih,pow_succ]
      ring

theorem product_scale (f : RTree → R) (l : Multiset RTree) (A : R) :
    product (fun z => A * f z) l = A^l.card * product f l := by
  rw [product,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  rfl

theorem lin_scale (g f : RTree → R) (l : Multiset RTree) (A : R) (j : ℕ) :
    (linProd g (fun z => A*f z) l).coeff j = A^j * (linProd g f l).coeff j := by
  induction l using Multiset.induction_on generalizing j with
  | empty =>
    rw [linProd,linProd,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · next h => subst j; simp
    simp
  | cons z l ih =>
    cases j with
    | zero => rw [lin_zero,lin_zero,pow_zero,one_mul]
    | succ j =>
      rw [lin_coeff,lin_coeff,ih,ih,pow_succ]
      ring

theorem lin_first_const (f : RTree → R) (hl : 1 ≤ l.card) (A : R) :
    (linProd f (fun _ => A) l).coeff 1 = A * sel f l (l.card-1) := by
  simpa only [mul_one,pow_one,lin_sel f l hl] using lin_scale f (fun _ => 1) l A 1

theorem product_omit (hf : ∀ z ∈ l, (wt (f z)).natDegree ≤ L)
    (hs : l.card = m) (hm : 2 ≤ m) (hp : (m-1)*L ≤ n) (hn : 0 < n) :
    layer (product (fun z => f z + -1) l) n =
      layer (product f l) n - layer (sel f l (m-1)) n := by
  have hh : product (fun z => f z + -1) l = (linProd f (fun _ => 1) l).eval (-1) := by
    simp only [lin_eval,mul_one]
  rw [hh,eval_eq_sum_range' (Nat.lt_succ_of_le ((lin_degree _ _ _).trans_eq hs)),layer_sum]
  have he : ∀ i ∈ Finset.range (m+1), i ≠ 0 → i ≠ 1 →
      layer ((linProd f (fun _ => 1) l).coeff i * (-1)^i) n = 0 := by
    intro i hi h0 h1
    have hi' := Finset.mem_range.mp hi
    have hlt : (m-i)*L < n := by
      by_cases hz : L = 0
      · simp [hz,hn]
      exact (Nat.mul_lt_mul_of_pos_right (by omega : m-i < m-1)
        (Nat.pos_of_ne_zero hz)).trans_le hp
    have hA : Pure 0 ((-1:R)^i) := by simp [Pure]
    rw [layer_mul_zero hA,lin_sel _ _ (by omega),hs,
      show layer (sel f l (m-i)) n = 0 from
        coeff_eq_zero_of_natDegree_lt ((sel_bound hf _).trans_lt hlt),zero_mul]
  rw [← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (m+1) by simp),
    Finset.sum_eq_single_of_mem 1 (by simp; omega)]
  · rw [lin_zero,pow_zero,mul_one,pow_one,mul_neg_one,lin_sel _ _ (by omega),hs,
      show layer (-sel f l (m-1)) n = -layer (sel f l (m-1)) n by simp [layer],sub_eq_add_neg]
  intro i hi hne
  exact he i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1 hne

end StanleyM3.Pairing

