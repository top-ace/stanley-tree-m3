module
public import StanleyM3.HFT.Specialization
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {w : RTree}

variable {v' : RTree} {c c' : E}

def S (π : R →+* E) (v : RTree) (c : E) := v.L.map π + C c

theorem D_decompose (h : WithChild j x z v) :
    x.D = v.L * z.D + C x.U := by
  rw [D_eq,L_eq,L_eq,h.2,Multiset.map_cons,Multiset.prod_cons]; ring

omit [CharZero E]
theorem slope_info (π : R →+* E) (v : RTree) (c : E) :
    (S π v c).Monic ∧ (S π v c).natDegree = v.order ∧ (S π v c).coeff 0 = c := by
  have h : (C c).natDegree < (v.L.map π).natDegree := by
    rw [v.L_monic.natDegree_map,L_degree,natDegree_C]; exact v.order_pos
  unfold S
  rw [natDegree_add_eq_left_of_natDegree_lt h,v.L_monic.natDegree_map,L_degree,
    coeff_add,coeff_map,core_zero,map_zero,zero_add,coeff_C_zero]
  exact ⟨(v.L_monic.map _).add_of_left (degree_lt_degree h),rfl,rfl⟩

theorem low_core (h : Short j x) : LowPoly (j+1) x.L := cut_core h

theorem low_upper (ho : v.order < j) : LowPoly (j+1) v.L :=
  low_core (fun _ ha => (child_lt ha).le.trans ho.le)

theorem low_whole (ho : x.order = j) : LowPoly (j+1) x.D := cut_tree ho.le

theorem collide_whole (hi : Independent π r) (hj : j < r) (hb : r ≤ 2*j)
    (hx : x.order = r) (hy : y.order = j) (h : WithChild j x z v)
    (hn : π x.U ≠ 0) (he : x.D.map π = S π v c * y.D.map π) : False := by
  have ho := upper_order h
  have hu : π x.U = c * π y.U := by
    have hz := congrArg (eval 0) he
    rw [eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
      (slope_info _ _ _).2.2,coeff_map,coeff_map,D_eq,D_eq,coeff_add,coeff_add,
      core_zero,core_zero,zero_add,zero_add,coeff_C_zero,coeff_C_zero] at hz
    exact hz
  have hh : (v.L * (z.D-y.D)).map π = C c * y.L.map π := by
    rw [D_decompose h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hu,map_mul,S] at he
    have e : y.D.map π = y.L.map π + C (π y.U) := by rw [D_eq,Polynomial.map_add,Polynomial.map_C]
    rw [Polynomial.map_mul,Polynomial.map_sub]
    linear_combination he + C c * e
  have hl : LowPoly (j+1) y.L := low_core (fun _ hy' => by have := child_lt hy'; omega)
  obtain ⟨a,b,ha,hab⟩ := specialize_scalar hi hj ((low_core (show Short j v from fun _ ha => (child_lt ha).le.trans (by omega))).mul
    ((low_whole h.1).sub (low_whole hy))) hl hh (stripped_ne _)
  rw [Polynomial.map_mul,Polynomial.map_sub] at hab
  have hey : z = y := barred_whole (v := v) (h.1.trans hy.symm) a b ha hab
  rw [hey,sub_self,mul_zero,Polynomial.map_zero] at hh
  have hc := (mul_eq_zero.mp hh.symm).resolve_right ((y.L_monic.map π).ne_zero)
  exact hn (by rw [hu,C_eq_zero.mp hc,zero_mul])

theorem diff_degree (π : R →+* E) (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i) :
    (x.D.map π - y.D.map π).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hn : i ≠ 0 := by omega
  simp only [coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hn,↓reduceIte,ht i hi,sub_self]

theorem slope_diff (h : WithChild j x z v)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) :
    S π v c - S π v' c' = C (c-c') := by
  have eq : x.D.map π * (S π v c - S π v' c') =
      (x.D.map π - y.D.map π) * S π v c := by rw [mul_sub,sub_mul,he]
  have hd : (S π v c - S π v' c').natDegree = 0 := by
    by_cases hz : S π v c - S π v' c' = 0
    · rw [hz,natDegree_zero]
    have hd := natDegree_mul_le (p := x.D.map π - y.D.map π) (q := S π v c)
    rw [← eq,natDegree_mul (x.D_monic.map π).ne_zero hz,
      x.D_monic.natDegree_map,D_degree,(slope_info _ _ _).2.1] at hd
    have := diff_degree π ht
    have := upper_order h
    omega
  have e := eq_C_of_natDegree_eq_zero hd
  rwa [coeff_sub,(slope_info _ _ _).2.2,(slope_info _ _ _).2.2] at e


theorem delta_formula (h : WithChild j x z v)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) :
    c-c' = π (theta j x - theta j y) := by
  have hs := slope_diff h ht he
  have eq : x.D.map π * C (c-c') = (x.D.map π - y.D.map π) * S π v c := by
    rw [← hs,mul_sub,sub_mul,he]
  have hd := diff_degree π ht
  have hm := (slope_info π v c).1
  have hx := upper_order h
  have hj : j ≠ 0 := h.1 ▸ z.order_pos.ne'
  have ec := congrArg (fun P : E[X] => P.coeff x.order) eq
  rw [coeff_mul_C,← D_degree x,← x.D_monic.natDegree_map π,(x.D_monic.map π).coeff_natDegree,
    one_mul,x.D_monic.natDegree_map,D_degree,hx,← (slope_info π v c).2.1] at ec
  rcases hd.eq_or_lt with he'|he'
  case inl =>
    have hf := coeff_mul_degree_add_degree (x.D.map π-y.D.map π) (S π v c)
    rw [hm.leadingCoeff,mul_one,← coeff_natDegree,he'] at hf
    rw [hf] at ec
    simp only [coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hj,↓reduceIte,add_zero] at ec
    rwa [map_sub,theta,theta]
  case inr =>
    have hf := coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_right he' (S π v c).natDegree))
    rw [hf,← coeff_eq_zero_of_natDegree_lt he'] at ec
    simp only [coeff_sub,coeff_map,D_eq,coeff_add,coeff_C,hj,↓reduceIte,add_zero] at ec
    rwa [map_sub,theta,theta]


theorem upper_same (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) : v = v' := by
  have hs := slope_diff h ht he
  have := upper_order h
  have := upper_order h'
  apply core_inj (by omega)
  apply low_equal hi hj (low_upper (by omega)) (low_upper (by omega))
  rw [S,S,map_sub] at hs
  linear_combination hs

theorem collide_max (hi : Independent π r) (hj : j < r) (hb : r < 2*j)
    (hx : x.order = r) (hy : y.order = r)
    (h : WithChild j x z v) (h' : WithChild j y w v')
    (hsx : Short j x) (hsy : Short j y)
    (ht : ∀ i, j < i → x.L.coeff i = y.L.coeff i) (hne : x ≠ y)
    (he : x.D.map π * S π v' c' = y.D.map π * S π v c) : False := by
  obtain rfl := upper_same hi hj hb hx hy h h' ht he
  have hw : z ≠ w := by
    intro eq
    have hh : x.children = y.children := by rw [h.2,h'.2,eq]
    exact hne (by simpa using congrArg node hh)
  have hn : (z.D-w.D).map barR ≠ 0 := by
    rw [Polynomial.map_sub]
    exact sub_ne_zero.mpr (fun e => hw (barred_injective e))
  have hδ := delta_formula h ht he
  let δ := theta j x-theta j y
  let b := x.U-y.U
  let W := z.D-w.D
  have heq : (C δ*z.D-C b-v.L*W).map π = C c * W.map π := by
    have e : x.D.map π * C (c-c') = (x.D.map π - y.D.map π) * S π v c := by
      rw [← slope_diff h ht he,mul_sub,sub_mul,he]
    have ed : x.D-y.D = v.L*W+C b := by
      unfold W b
      rw [D_decompose h,D_decompose h',map_sub]; ring
    rw [← Polynomial.map_sub,ed,D_decompose h,S,Polynomial.map_add,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C] at e
    have hz : v.L.map π ≠ 0 := (v.L_monic.map _).ne_zero
    have et : C (π x.U) * C (c-c') = C (π b) * C c := by
      have e0 := congrArg (eval 0) e
      have hv : (v.L.map π).eval 0 = 0 := by
        rw [← coeff_zero_eq_eval_zero,coeff_map,core_zero,map_zero]
      simp only [eval_mul,eval_add,eval_C,hv,zero_mul,zero_add] at e0
      rw [← map_mul,← map_mul,e0]
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,show π δ = c-c' from hδ.symm] 
    apply mul_left_cancel₀ hz
    linear_combination e - et
  have hb' : cut j b = b := by
    have e := translated_same hy hx ht
    rw [translated_eq hx hsx hj,translated_eq hy hsy hj] at e
    unfold b
    rw [map_sub]
    linear_combination -e
  have h1 : LowPoly (j+1) (C δ) := by
    unfold LowPoly
    rw [Polynomial.map_C]
    apply congrArg C
    change cut j (theta j x - theta j y) = _
    rw [map_sub,theta,theta,cut_coeff hsx,cut_coeff hsy]
    rfl
  have h2 : LowPoly (j+1) (C b) := by unfold LowPoly; rw [Polynomial.map_C]; exact congrArg C hb'
  have h3 := (low_whole h.1).sub (low_whole h'.1)
  have ho := upper_order h
  obtain ⟨a,b',ha,hab⟩ := specialize_scalar hi hj
    (((h1.mul (low_whole h.1)).sub h2).sub ((low_upper (by omega : v.order < j)).mul h3))
    h3 heq hn
  have hz : barR b = 0 := by unfold b; rw [map_sub,same_bar_U (hx.trans hy.symm),sub_self]
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,hz,map_zero,sub_zero] at hab
  exact barred_max (v := v) (h.1.trans h'.1.symm) hw a b' (barR δ) ha hab

end StanleyM3.HFT.High
