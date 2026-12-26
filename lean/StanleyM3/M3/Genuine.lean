module
public import StanleyM3.M3.First

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem agree_sum {ι : Type} {s : Finset ι} {f g : ι → R}
    (h : ∀ i ∈ s, Agree n (f i) (g i)) :
    Agree n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro j hj
  simp only [layer,map_sum,finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => h i hi j hj

theorem agree_sum_zero {ι : Type} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Agree n (f i) 0) : Agree n (∑ i ∈ s, f i) 0 := by
  simpa using agree_sum (g:=fun _ => (0:R)) h

theorem eval_isolate {f : R[X]} (hd : f.natDegree ≤ m)
    (hl : ∀ j < m, Agree n (f.coeff j) 0) (A : R) :
    Agree n (f.eval A) (f.coeff m*A^m) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_range_succ]
  have h : Agree n (∑ i ∈ Finset.range m, f.coeff i*A^i) 0 := by
    apply agree_sum_zero
    intro i hi
    simpa using (hl i (Finset.mem_range.mp hi)).mul (Agree.refl n (A^i))
  simpa using h.add (Agree.refl n (f.coeff m*A^m))

theorem isolate {f : R} (hd : (mark a f).natDegree ≤ m)
    (hl : Agree ((m-1)*a+n) f 0) (A : R) :
    Agree n (subst a A f) ((mark a f).coeff m*A^m) := by
  rw [← mark_eval]
  refine eval_isolate hd (fun j hj => ?_) _
  have e := hl.marked a j
  rw [map_zero,coeff_zero] at e
  have hh := Nat.mul_le_mul_right a (show j ≤ m-1 by omega)
  rw [mul_comm a] at e
  exact e.mono (by omega)

theorem marked_degree (ha : ∀ x ∈ l, x.order = a) (hb : ∀ x ∈ u, x.order < a) :
    (mark a (forest l * forest u)).natDegree ≤ l.card := by
  rw [map_mul,mark_low (HFT.forest_low hb)]
  exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact marked_forest_deg ha)

variable (q : Pair a m s l h u v)
include q

theorem Pair.mark_head (he : u ≠ v) (hA : Starts 0 A) :
    Starts (gap l h u v) (subst a A (forest l*forest u - forest h*forest v)) := by
  have hd : (mark a (forest l*forest u - forest h*forest v)).natDegree ≤ m := by
    rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le
      ((marked_degree q.left q.smallL).trans_eq q.lenL)
      ((marked_degree q.right q.smallR).trans_eq q.lenR))
  obtain ⟨hne,hs,_⟩ := q.small_first he
  have hh := agree_sub.mpr q.interval
  rw [add_assoc] at hh
  have e := isolate hd hh A
  have h₁ := marked_top q.left
  have h₂ := marked_top q.right
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [map_sub (mark a),coeff_sub,marked_product q.smallL,marked_product q.smallR,h₁,h₂,
    one_mul,one_mul] at e
  unfold gap discrepancy
  rw [ite_eq_right he]
  have t := (starts (sub_ne_zero.mpr hne)).mul (hA.pow m)
  rw [zero_mul,add_zero] at t
  exact t.congr (e.symm.mono (by omega))

theorem Pair.mark_next (he : u = v) (hA : Starts 0 A) :
    Starts (gap l h u v) (subst a A (forest l - forest h)) := by
  have hm := q.three
  have hl := marked_top q.left
  have hr := marked_top q.right
  rw [q.lenL] at hl
  rw [q.lenR] at hr
  have hd : (mark a (forest l - forest h)).natDegree ≤ m-1 := by
    rw [map_sub]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases e : i = m
    · rw [e,coeff_sub,hl,hr,sub_self]
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_sub_le ..).trans_lt (max_lt
      ((marked_forest_deg q.left).trans_lt (by rw [q.lenL];omega))
      ((marked_forest_deg q.right).trans_lt (by rw [q.lenR];omega)))
  obtain ⟨hne,hs⟩ := q.big_first he
  have hh := agree_sub.mpr (q.cancel he).2
  have e := isolate (n:=a) hd (hh.mono (by
    rw [← Nat.succ_mul,show (m-1-1).succ = m-1 by omega];omega)) A
  have h₁ := marked_second q.left (by rw [q.lenL];omega)
  have h₂ := marked_second q.right (by rw [q.lenR];omega)
  rw [q.lenL] at h₁
  rw [q.lenR] at h₂
  rw [map_sub (mark a),coeff_sub,h₁,h₂] at e
  have ee := e.trans (((sum_tail_prefix q.left).sub (sum_tail_prefix q.right)).mul
    (Agree.refl a (A^(m-1))))
  unfold gap discrepancy
  rw [ite_eq_left he]
  have t := (starts (sub_ne_zero.mpr hne)).mul (hA.pow (m-1))
  rw [zero_mul,add_zero] at t
  exact t.congr (ee.symm.mono hs)

end StanleyM3.M3
