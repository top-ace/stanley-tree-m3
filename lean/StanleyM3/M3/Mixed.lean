module
public import StanleyM3.M3.Shift

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_comm)
open Connected (pderiv_complete pderiv_layer)
variable {t : ℕ}

/-- Mixed partials count ordered, distinct choices of branches at the two marks. -/
def mix (a r j t : ℕ) (F : R) := pd r t (pd a j F)

theorem mix_complete (F : R) (ha : 0 < a) (hr : 0 < r) (hn : n = j*a+t*r+i) :
    mix a r j t (complete n F) = j • layer (mix a r (j-1) t F) i +
      t • layer (mix a r j (t-1) F) i + complete i (mix a r j t F) := by
  have e (A B : R) (u : ℕ) : pd r u (j • A+B) = j • pd r u A + pd r u B := by
    induction u with
    | zero => rfl
    | succ u ih => rw [pd_succ,ih,map_add,map_nsmul,pd_succ,pd_succ]
  unfold mix
  rw [pd_complete F ha (by omega),e,pd_layer,ite_eq_left (by omega),
    pd_complete _ hr (by omega),show n-j*a-t*r = i by omega,add_assoc]

theorem mix_comm (a r j t b : ℕ) (F : R) :
    pderiv b (mix a r j t F) = mix a r j t (pderiv b F) := by
  rw [mix,pd_comm,pd_comm];rfl

theorem mix_succ (a r j t : ℕ) (F : R) :
    mix a r (j+1) t F = pderiv a (mix a r j t F) := by
  rw [mix,mix,pd_succ a,pd_comm (pd a j F)]

theorem mix_sub (a r j t : ℕ) (F G : R) :
    mix a r j t (F-G) = mix a r j t F - mix a r j t G := by
  rw [mix,pd_sub,pd_sub];rfl

theorem mix_relation (hd : pderiv b F = E * pderiv a F) (he : pderiv a E = 0)
    (he' : pderiv r E = 0) (j t : ℕ) :
    pderiv b (mix a r j t F) = E * mix a r (j+1) t F := by
  rw [mix,pd_comm,pd_relation hd he,pd_const_mul he'];rfl

theorem mix_vanish (hz : complete n F = 0) (ha : 0 < a) (hr : 0 < r)
    (hb : 0 < b) (hn : n = j*a+t*r+b+i) (hd : pderiv b F = E*pderiv a F)
    (he : pderiv a E = 0) (he' : pderiv r E = 0)
    (hp : mix a r (j+1) t F = 0) (hv : Agree i (mix a r j t F) 0)
    (hw : 0 < t → Agree (i+1) (mix a r (j+1) (t-1) F) 0)
    (hc : 0 ≤ MvPolynomial.constantCoeff (layer E 0)) :
    layer (mix a r j t F) i = 0 := by
  have h := congrArg (pderiv b) (mix_complete F ha hr (show n = j*a+t*r+(b+i) by omega))
  rw [hz,show mix a r j t 0 = 0 by simp [mix],map_zero,
    map_add,map_add,map_nsmul,map_nsmul,pderiv_layer,pderiv_layer,
    ite_eq_left (by omega),ite_eq_left (by omega),pderiv_complete _ hb (by omega),
    show b+i-b=i by omega, mix_relation hd he he',mix_relation hd he he',mix_relation hd he he',
    hp,mul_zero,show complete i 0 = 0 by simp [complete,layer],add_zero] at h
  have ht : t • layer (E*mix a r (j+1) (t-1) F) i = 0 := by
    by_cases hh : t = 0
    · rw [hh,zero_smul]
    rw [layers_agree ((hw (by omega)).vanish_right _) (by omega),smul_zero]
  rw [ht,add_zero] at h
  apply kill_at (j:=j) hv hc
  cases j with
  | zero => simpa only [zero_smul] using h.symm
  | succ j => rwa [Nat.add_sub_cancel,eq_comm] at h

theorem Agree.iter (h : Agree n F G) (a j : ℕ) :
    Agree (n-j*a) (M3.pd a j F) (M3.pd a j G) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Nat.succ_mul,← Nat.sub_sub,pd_succ,pd_succ]; exact ih.pd _

theorem Pair.mix_low (q : Pair a m s l h u v) (hi : j*a+t*r+i ≤ (m-1)*a+s) :
    layer (mix a r j t (delta l h u v)) i = 0 := by
  have h := ((agree_sub.mpr q.interval).iter a j).iter r t
  rw [pd_zero_poly,pd_zero_poly] at h
  exact layers_agree h (by omega)

theorem pd_bound (h : (wt F).natDegree ≤ a) (r : ℕ) :
    (wt (pderiv r F)).natDegree ≤ a-r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e := Connected.pderiv_layer F (r+i) r
  rw [ite_eq_left (by omega),show r+i-r=i by omega,show layer F (r+i) = 0 from
    coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega)),map_zero] at e
  exact e.symm


theorem Prepared.mix_prefix (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (high : a < 2*r) (hn : j*a+t*r+r+k ≤ m*a+s+1)
    (hz : mix a r (j+1) t (delta l h u v) = 0)
    (hw : 0 < t → Agree k (mix a r (j+1) (t-1) (delta l h u v)) 0) :
    Agree k (mix a r j t (delta l h u v)) 0 := by
  apply agree_zero.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : j*a+t*r+i ≤ (m-1)*a+s
    · exact q.mix_low h
    let b := m*a+s+1-(j*a+t*r+i)
    have hma : m*a = (m-1)*a+a := by
      have hm := q.three
      exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
    have hb : r < b := by unfold b;omega
    have hb' : b ≤ a := by unfold b;omega
    obtain ⟨x,hx⟩ := q.exists_left
    have he : pderiv a (pderiv b x.Q) = 0 := by
      rw [pderiv_comm,top_deriv (q.left _ hx),MvPolynomial.pderiv_one]
    have he' : pderiv r (pderiv b x.Q) = 0 :=
      Connected.pderiv_of_degree ((pd_bound ((bounds x).1.trans_eq (q.left x hx)) b).trans_lt
        (by omega))
    refine mix_vanish (zero_delta q) q.pos (by omega) (by omega)
      (show m*a+s+1 = j*a+t*r+b+i by unfold b;omega)
      (hp.relation q hx hb hb') he he' hz
      (agree_zero.mpr fun d hd => ih d hd (by omega)) (fun ht => (hw ht).mono hi) ?_
    rw [Centroid.constant_layer,ite_eq_left rfl,Centroid.single_deriv,Centroid.coeff_Q]
    exact Nat.cast_nonneg _

end StanleyM3.M3
