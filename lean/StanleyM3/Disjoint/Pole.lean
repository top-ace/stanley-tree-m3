module
public import StanleyM3.Disjoint.Reciprocal

/-! A divided-difference pole test for interclass contacts of varying
orders. Multiplication by tᵠ lets the leading coefficient of the
tangent read exactly the reciprocal sum at the maximal contact q. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset HighCol
open scoped Classical
variable {K : Type} [Field K] {ι : Type}
variable {f : ι → R[X]} {g : ι → K[X]} {l h t : Multiset ι} {x y z : ι}
variable {F G : K[X]} {D : R[X]} {n j w q : ℕ} {a b : K} {π : R →+* K[X]}

theorem face_at (h : Face π D G) (hg : G ≠ 0) :
    At D G.natTrailingDegree D.trailingCoeff := by
  rw [← (h.other hg).2.1]; exact at_order _

theorem face_ne (h : Face π D G) (hg : G ≠ 0) : D.trailingCoeff ≠ 0 := by
  intro he
  have hv := (h.other hg).2.2.coeff
  rw [he,map_zero,coeff_zero] at hv
  exact trailingCoeff_ne_zero.mpr hg hv.symm

theorem at_power (h : n ≤ q) :
    At ((X:R[X])^q) n (if n=q then 1 else 0) :=
  ⟨pow_dvd_pow _ h,coeff_X_pow _ _⟩

theorem flag_proj (π : R →+* K[X]) (n q : ℕ) :
    π (if n=q then (1:R) else 0) = C (if n=q then (1:K) else 0) := by
  split <;> simp

theorem Lead.flag (hb : Lead (π D.trailingCoeff) n b) (k q : ℕ) :
    Lead (X * (π ((if k=q then (1:R) else 0) * D.trailingCoeff))) (n+1)
      ((if k=q then 1 else 0)*b) := by
  rw [map_mul,flag_proj]
  apply Lead.shift
  refine ⟨dvd_mul_of_dvd_right hb.dvd _,?_⟩
  rw [coeff_C_mul,hb.coeff]

def rhoSum (g : ι → K[X]) (q : ℕ) (x : ι) (t : Multiset ι) :=
  (t.map fun y => residue q (g x) (g y)).sum

theorem outside (hx : ∀ y ∈ t, Face π (f y-f x) (g y-g x))
    (hz : ∀ y ∈ t, Face π (f y-f z) (g y-g z)) (he : g z = g x)
    (ht : ∀ y ∈ t, g y ≠ g x) (hq : ∀ y ∈ t, depth (g x) (g y) ≤ q) :
    ∃ n P D, P ≠ 0 ∧
      (cross f t x).natTrailingDegree = n ∧ (cross f t z).natTrailingDegree = n ∧
      Lead (π (cross f t x).trailingCoeff) t.card P ∧
      Lead (π (cross f t z).trailingCoeff) t.card P ∧
      At (X^q * tangent f t x z) n D ∧ Lead (X * π D) t.card (P * rhoSum g q x t) := by
  induction t using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,0,one_ne_zero,?_⟩
    simp only [cross,tangent,factors,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,
      diff_one,mul_zero,natTrailingDegree_one,trailingCoeff_eq_coeff_zero
      (show (1 : R[X]).coeff 0 ≠ 0 by simp),coeff_one,map_zero,
      rhoSum,Multiset.sum_zero]
    exact ⟨trivial,trivial,⟨by simp,by simp⟩,⟨by simp,by simp⟩,⟨by simp,by simp⟩,⟨by simp,by simp⟩⟩
  | @cons y t ih =>
    obtain ⟨n,P,D,hP,h1,h2,h3,h4,h5,h6⟩ := ih
      (fun _ h => hx _ (Multiset.mem_cons_of_mem h))
      (fun _ h => hz _ (Multiset.mem_cons_of_mem h))
      (fun _ h => ht _ (Multiset.mem_cons_of_mem h))
      (fun _ h => hq _ (Multiset.mem_cons_of_mem h))
    have hy := Multiset.mem_cons_self y t
    have ha := hx _ hy
    have hb := hz _ hy
    rw [he] at hb
    let k := depth (g x) (g y)
    let v := (g y-g x).trailingCoeff
    have hv : g y-g x ≠ 0 := sub_ne_zero.mpr (ht _ hy)
    have hv' : v ≠ 0 := trailingCoeff_ne_zero.mpr hv
    have hk := hq y hy
    have hx' := face_at ha hv
    have hz' := face_at hb hv
    have hx'' := at_order (cross f t x)
    have hz'' := at_order (cross f t z)
    rw [h1] at hx''
    rw [h2] at hz''
    have hn1 : (cross f t x).trailingCoeff ≠ 0 := by
      intro e; have hh := h3.coeff; rw [e,map_zero,coeff_zero] at hh; exact hP hh.symm
    have hn2 : (cross f t z).trailingCoeff ≠ 0 := by
      intro e; have hh := h4.coeff; rw [e,map_zero,coeff_zero] at hh; exact hP hh.symm
    let W := (f y-f x).trailingCoeff * D +
      (if k=q then (1:R) else 0) * (cross f t z).trailingCoeff
    refine ⟨k+n,v*P,W,mul_ne_zero hv' hP,?_,?_,?_,?_,?_,?_⟩
    · rw [cross_cons]
      exact (hx'.mul hx'').order (mul_ne_zero (face_ne ha hv) hn1)
    · rw [cross_cons]
      exact (hz'.mul hz'').order (mul_ne_zero (face_ne hb hv) hn2)
    · rw [cross_cons,trailingCoeff_mul,map_mul,Multiset.card_cons,Nat.add_comm]
      exact (ha.other hv).2.2.mul h3
    · rw [cross_cons,trailingCoeff_mul,map_mul,Multiset.card_cons,Nat.add_comm]
      exact (hb.other hv).2.2.mul h4
    · rw [tangent_cons,mul_add,mul_left_comm]
      exact (hx'.mul h5).add ((at_power hk).mul hz'')
    unfold W
    rw [map_add,mul_add,map_mul,mul_left_comm,Multiset.card_cons,rhoSum,Multiset.map_cons,
      Multiset.sum_cons]
    have hh := (ha.other hv).2.2.mul h6
    rw [Nat.add_comm] at hh
    have hi := hh.add (h4.flag k q)
    convert hi using 1
    change v * P * ((if k=q then v⁻¹ else 0) + rhoSum g q x t) =
      v * (P * rhoSum g q x t) + (if k=q then 1 else 0)*P
    split
    · rw [mul_add,mul_comm v P,mul_assoc P,mul_inv_cancel₀ hv']; ring
    ring


theorem inside_regular (hx : ∀ y ∈ t, Face π (f y-f x) (g y-g x))
    (ht : ∀ y ∈ t, g y = g x) : (π (cross f t x).trailingCoeff).coeff 0 ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty => simp [cross,trailingCoeff_eq_coeff_zero (show (1:R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    rw [cross_cons,trailingCoeff_mul,map_mul,Obstruction.mul_0]
    exact mul_ne_zero ((hx _ (Multiset.mem_cons_self ..)).same (sub_eq_zero.mpr
      (ht _ (Multiset.mem_cons_self ..)))) (ih
        (fun _ h => hx _ (Multiset.mem_cons_of_mem h)) (fun _ h => ht _ (Multiset.mem_cons_of_mem h)))

theorem coeff_factor {A B U V : R[X]} {c d b : R} (hc : At A n c) (hn : c ≠ 0)
    (hd : At U n d) (hb : At B j b) (hq : 0 < q)
    (hz : X^(n+j+q) ∣ A*V + U*B) : c ∣ d*b := by
  have ht := hd.mul hb
  have hv : X^(n+j) ∣ A*V := (dvd_add_left ht.dvd).mp (mono_dvd hz (by omega))
  have he := X_pow_dvd_iff.mp hz (n+j) (by omega)
  rw [coeff_add,ht.coeff] at he
  have h : c ∣ (A*V).coeff (n+j) + d*b := he.symm ▸ (dvd_zero c)
  exact (dvd_add_right (hc.factor_dvd hn hv)).mp h

theorem projected_pole {A B D : R} {a b : K} (hr : a ≠ 0)
    (ha : Lead (π A) n a) (hb : (π B).coeff 0 ≠ 0)
    (hd : Lead (X*π D) n (a*b)) (hh : A ∣ D*B) : b = 0 := by
  have he : X^(n+1) ∣ X*π D * π B := by
    rw [mul_assoc,← map_mul,pow_succ']
    exact mul_dvd_mul (dvd_refl _) (dvd_trans ha.dvd (map_dvd π hh))
  have hz := X_pow_dvd_iff.mp he n (by omega)
  rw [edge _ _ hd.dvd,hd.coeff] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hb)).resolve_left hr

theorem Faces.no_repeat (d : Faces π f g l h) (p : Rows f l h w)
    (hl : l = x ::ₘ z ::ₘ t) (he : g z = g x)
    (hq : 0 < q) (hmax : ∀ y ∈ h, depth (g x) (g y) ≤ q) :
    rhoSum g q x h = 0 := by
  let U := h.filter (fun y => g y ≠ g x)
  let V := h.filter (fun y => ¬g y ≠ g x)
  have hh : h = U+V := (Multiset.filter_add_not _ h).symm
  have hx : x ∈ l := by rw [hl]; simp
  have hz : z ∈ l := by rw [hl]; simp
  have hu (y) (hy : y ∈ U) : y ∈ h := (Multiset.mem_filter.mp hy).1
  have hv (y) (hy : y ∈ V) : g y = g x := not_not.mp (Multiset.mem_filter.mp hy).2
  obtain ⟨n,P,D,hP,h₁,h₂,h₃,h₄,h₅,h₆⟩ := outside
    (fun y hy => d x hx y (hu y hy)) (fun y hy => d z hz y (hu y hy)) he
    (fun _ hy => (Multiset.mem_filter.mp hy).2) (fun y hy => hmax _ (hu y hy))
  have hr := inside_regular (t := V) (fun y hy => d z hz y (Multiset.mem_filter.mp hy).1)
    (fun y hy => (hv _ hy).trans he.symm)
  have hf := p.order z hz
  have hn := p.nonzero z hz
  rw [hh,cross_add] at hf hn
  rw [natTrailingDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),h₂] at hf
  have ht : X^(w+q) ∣ X^q * tangent f h x z := by
    rw [Nat.add_comm,pow_add]
    exact mul_dvd_mul (dvd_refl _) (p.divided _ _ _ hl)
  rw [hh,tangent_add,mul_add,mul_left_comm,← mul_assoc (X^q),← hf] at ht
  have hA := at_order (cross f U x)
  rw [h₁] at hA
  have hn' : (cross f U x).trailingCoeff ≠ 0 := by
    intro e
    have hu := h₃.coeff
    rw [e,map_zero,coeff_zero] at hu
    exact hP hu.symm
  have hB := coeff_factor hA hn' h₅ (at_order _) hq ht
  have hC := projected_pole hP h₃ hr h₆ hB
  rw [hh,rhoSum,Multiset.map_add,Multiset.sum_add]
  have hD : (V.map fun y => residue q (g x) (g y)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro v hv'
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hv'
    rw [hv _ hy,residue,same_depth,ite_eq_right hq.ne]
  rw [hD,add_zero]
  exact hC



section Matching
variable [CharZero K] {l h : Multiset RTree} {f : RTree → R[X]} {g : RTree → K[X]}
    {x y : RTree}

theorem Faces.simple (d : Faces π f g l h) (p : Rows f l h w) (p' : Rows f h l w)
    (hx : x ∈ l) (hy : y ∈ h) (he : g x = g y) (hv : ¬ M3.Common (l+h) g) :
    (l.map g).Nodup := by
  have hl := d.cover p hx hy he
  have hr := d.swap.cover p' hy hx he.symm
  have hall (z) (hz : z ∈ l+h) : g z ∈ h.map g :=
    (Multiset.mem_add.mp hz).elim (fun h => hl (Multiset.mem_map_of_mem _ h))
      (fun h => Multiset.mem_map_of_mem _ h)
  have hv' : ¬ M3.Common h g := by
    intro hn
    apply hv
    intro z hz z' hz'
    obtain ⟨s,hs,hs'⟩ := Multiset.mem_map.mp (hall _ hz)
    obtain ⟨t,ht,ht'⟩ := Multiset.mem_map.mp (hall _ hz')
    exact hs'.symm.trans ((hn _ hs _ ht).trans ht')
  have hp (s) (hs : s ∈ h) (t) (ht : t ∈ h) (hne : g s ≠ g t) : 0 < depth (g s) (g t) := by
    obtain ⟨u,hu,hu'⟩ := Multiset.mem_map.mp (hr (Multiset.mem_map_of_mem g hs))
    rw [← hu'] at hne ⊢
    exact ((d _ hu _ ht).other (sub_ne_zero.mpr (Ne.symm hne))).1
  obtain ⟨b,hb,q,hq,hmax,hne⟩ := maximum_row g hv' hp
  have hs : (l.map g).count (g b) ≤ 1 := by
    by_contra! hh
    rw [Multiset.count_map] at hh
    let S := l.filter (fun x => g b = g x)
    have ht : 1 < S.card := hh
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S.card)
    obtain ⟨t,h₁⟩ := Multiset.exists_cons_of_mem hx
    rw [h₁,Multiset.card_cons] at ht
    obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t.card)
    obtain ⟨u,h₂⟩ := Multiset.exists_cons_of_mem hz
    have hx' : g b = g x := (Multiset.mem_filter.mp hx).2
    have hz' : g b = g z :=
      (Multiset.mem_filter.mp (show z ∈ S by rw [h₁]; exact Multiset.mem_cons_of_mem hz)).2
    have he' : l = x ::ₘ z ::ₘ (u + l.filter (fun y => ¬g b = g y)) := by
      calc
        l = S + l.filter (fun y => ¬g b = g y) := (Multiset.filter_add_not _ _).symm
        _ = _ := by rw [h₁,h₂,Multiset.cons_add,Multiset.cons_add]
    apply hne
    rw [hx']
    exact d.no_repeat p he' (hz'.symm.trans hx') hq
      (fun y hy => by rw [← hx']; exact hmax y hy)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro c
  by_cases hc : c ∈ l.map g
  · obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp (hl hc)
    rw [d.swap.counts p' hu hb]
    exact hs
  rw [Multiset.count_eq_zero.mpr hc]
  exact Nat.zero_le _

theorem Faces.matching (d : Faces π f g l h) (p : Rows f l h w) (p' : Rows f h l w)
    (hx : x ∈ l) (hy : y ∈ h) (he : g x = g y) (hv : ¬ M3.Common (l+h) g) :
    l.map g = h.map g ∧ (l.map g).Nodup := by
  have hl := d.simple p p' hx hy he hv
  have hr := d.swap.simple p' p hy hx he.symm (by rw [add_comm]; exact hv)
  refine ⟨Multiset.ext.mpr ?_,hl⟩
  intro c
  by_cases hc : c ∈ l.map g
  · exact (Multiset.count_eq_one_of_mem hl hc).trans
      (Multiset.count_eq_one_of_mem hr (d.cover p hx hy he hc)).symm
  exact (Multiset.count_eq_zero.mpr hc).trans
    (Multiset.count_eq_zero.mpr (fun hv => hc (d.swap.cover p' hy hx he.symm hv))).symm

end Matching


end StanleyM3.Disjoint
