module
public import StanleyM3.M3.CutRows

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT (cut)
open MvPolynomial (pderiv pderiv_comm)
def row (r a : ℕ) (l h u v : Multiset RTree) (j : ℕ) := cut r (col a l h u v j)

theorem layer_smul (n : ℕ) (F : R) (i : ℕ) : layer (n • F) i = n • layer F i := by
  simp only [layer,nsmul_eq_mul,map_mul,map_natCast,coeff_natCast_mul]

theorem lowComplete_smul (r n i : ℕ) (F : R) :
    lowComplete r i (n • F) = n • lowComplete r i F := by
  simp only [lowComplete,layer_smul,Finset.smul_sum,mul_smul_comm]

theorem factorial_cancel {F : R} (n : ℕ) (h : n.factorial • F = 0) : F = 0 := by
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem row_pd (r : ℕ) (hr : r < a) (j : ℕ) :
    cut r (pd a j (delta l h u v)) = j.factorial • row r a l h u v j :=
  cut_pd hr _ _

theorem Pair.rec0 (q : Pair a m s l h u v) (hr : r < a)
    (hn : m*a+s+1 = (j+1)*a+i) :
    layer (row r a l h u v j) i + lowComplete r i (row r a l h u v (j+1)) = 0 := by
  have e := comp0 (zero_delta q) q.pos r hn
  rw [Nat.add_sub_cancel,row_pd r hr,row_pd r hr,layer_smul,lowComplete_smul,
    smul_smul,← Nat.factorial_succ,← smul_add] at e
  exact factorial_cancel _ e

theorem Prepared.rec1 (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) (hr : r < b) (hb : b ≤ a) (hn : m*a+s+1 = j*a+b+i) :
    j • layer (cut r (pderiv b x.Q) * row r a l h u v j) i +
      layer (row r a l h u v j) i +
      (j+1) • lowComplete r i (cut r (pderiv b x.Q) * row r a l h u v (j+1)) = 0 := by
  have h := hr.trans_le hb
  have he : pderiv a (pderiv b x.Q) = 0 := by
    rw [pderiv_comm,top_deriv (q.left _ hx),MvPolynomial.pderiv_one]
  have e := comp1 (zero_delta q) q.pos (Nat.zero_le r |>.trans_lt hr)
    (hp.relation q hx hr hb) he r hn
  rw [row_pd r h,row_pd r h,mul_smul_comm,mul_smul_comm,layer_smul,layer_smul,
    lowComplete_smul,smul_comm j,Nat.factorial_succ,mul_comm (j+1),mul_smul,
    ← smul_add,← smul_add] at e
  exact factorial_cancel _ e

theorem Pair.row_top (q : Pair a m s l h u v) (hp : Prepared a r l h u v) :
    row r a l h u v m = forest u - forest v := by
  rw [row,q.col_top,map_sub,
    forest_cut (fun x hx => hp.small x (Multiset.mem_add.mpr (.inl hx))),
    forest_cut (fun x hx => hp.small x (Multiset.mem_add.mpr (.inr hx)))]

theorem Pair.row_over (q : Pair a m s l h u v) (hj : m < j) :
    row r a l h u v j = 0 := by
  rw [row,col,coeff_eq_zero_of_natDegree_lt (q.degree.trans_lt hj),map_zero]

theorem Pair.row_low (q : Pair a m s l h u v) (hi : j*a+i ≤ (m-1)*a+s) :
    layer (row r a l h u v j) i = 0 := by
  rw [row,← cut_layer,layers_agree (q.col_low j) (by rw [mul_comm a];omega),map_zero]

theorem Pair.row_high (q : Pair a m s l h u v) (hi : m*a+s < j*a+i) :
    layer (row r a l h u v j) i = 0 := by
  rw [row,← cut_layer,q.col_high (by rw [mul_comm a,add_comm i];exact hi),map_zero]


theorem product_at (E : R) (h : Agree i F 0) :
    layer (E * F) i = layer E 0 * layer F i := by
  rw [layer,map_mul,coeff_mul,Finset.sum_eq_single_of_mem (0,i) (by simp)]
  · rfl
  rintro ⟨u,v⟩ huv hne
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at huv hne
  rw [show (wt F).coeff v = 0 from layers_agree h (by omega),mul_zero]

theorem nonneg_mark (x : RTree) (b r : ℕ) :
    0 ≤ MvPolynomial.constantCoeff (layer (cut r (pderiv b x.Q)) 0) := by
  rw [Centroid.constant_layer,ite_eq_left rfl,cut_const,Centroid.single_deriv,Centroid.coeff_Q]
  exact Nat.cast_nonneg _

theorem kill_at (h : Agree i F 0) (hE : 0 ≤ MvPolynomial.constantCoeff (layer E 0))
    (he : j • layer (E*F) i + layer F i = 0) : layer F i = 0 := by
  rw [product_at _ h,nsmul_eq_mul,← mul_assoc,← add_one_mul] at he
  apply (mul_eq_zero.mp he).resolve_left
  intro bad
  have hh := congrArg MvPolynomial.constantCoeff bad
  rw [map_add,map_one,map_mul,map_natCast,map_zero] at hh
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg j) hE) zero_lt_one).ne' hh

theorem Prepared.vanish_at (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (_hr : r < a) (hi : r+i ≤ s) : layer (forest u-forest v) i = 0 := by
  rw [← q.row_top hp]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hl : m*a = (m-1)*a+a := by
      have hm := q.three
      exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
    by_cases low : m*a+i ≤ (m-1)*a+s
    · exact q.row_low low
    have hv : Agree i (row r a l h u v m) 0 :=
      agree_zero.mpr (fun j hj => ih j hj (by omega))
    obtain ⟨x,hx⟩ := q.exists_left
    have h := hp.rec1 q (j:=m) (i:=i) (b:=s+1-i) hx (by omega) (by omega) (by omega)
    rw [q.row_over (Nat.lt_succ_self _),mul_zero] at h
    have hz : lowComplete r i 0 = 0 := by simp [lowComplete,layer]
    rw [hz,smul_zero,add_zero] at h
    exact kill_at hv (nonneg_mark x _ _) h

theorem Prepared.vanish (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (hs : r ≤ s) : Agree (s-r+1) (forest u) (forest v) :=
  agree_sub.mp (agree_zero.mpr fun _ hi => hp.vanish_at q hr (by omega))

end StanleyM3.M3
