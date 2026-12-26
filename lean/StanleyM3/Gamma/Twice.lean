module
public import StanleyM3.Gamma.UpperTypes

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {U V : Multiset R} {B : R}

def packet (U : Multiset R) (B : R) : R[X] :=
  (U.map (fun u => C u+X*C B)).prod

theorem packet_eval (U : Multiset R) (B z : R) :
    (packet U B).eval z = (U.map fun u => u+z*B).prod := by
  rw [packet,eval_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,eval_add,eval_mul,eval_C,eval_X]

theorem packet_scale (U : Multiset R) (B : R) (i : ℕ) :
    (packet U B).coeff i = B^i * (packet U 1).coeff i := by
  induction U using Multiset.induction_on generalizing i with
  | empty =>
    rw [packet,packet,Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero,Multiset.prod_zero,
      coeff_one]
    split <;> simp_all
  | cons x t ih =>
    have he (b : R) : packet (x ::ₘ t) b = (C x+X*C b)*packet t b := by simp [packet]
    rw [he,he,add_mul,add_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
      mul_assoc X,mul_assoc X,ih]
    cases i with
    | zero => rw [coeff_X_mul_zero,coeff_X_mul_zero,pow_zero];ring
    | succ i =>
      rw [coeff_X_mul,coeff_X_mul,coeff_C_mul,coeff_C_mul,ih]
      ring

theorem packet_agree (hb : Starts 0 B)
    (h : ∀ z : ℚ, z ≠ 1 → Agree n ((packet U B).eval (scalar z)) ((packet V B).eval (scalar z)))
    (j : ℕ) : Agree n ((packet U 1).coeff j) ((packet V 1).coeff j) := by
  have he : Agree n ((packet U B).coeff j) ((packet V B).coeff j) := by
    intro i hi
    have hv : Pairing.focus i (packet U B) = Pairing.focus i (packet V B) :=
      eval_unique (fun z hz => by rw [focus_eval _ _ (pure_scalar z),focus_eval _ _ (pure_scalar z),
        h z hz i hi])
    rw [← focus_coeff,← focus_coeff,hv]
  rw [packet_scale U,packet_scale V,mul_comm,mul_comm (B^j)] at he
  have ht := hb.pow j
  rw [zero_mul] at ht
  exact he.cancel ht

theorem packet_newton {S : Type} [CommRing S] (π : R →+* S)
    (he : U.card = V.card) (hv : (packet U 1).map π=(packet V 1).map π) (r : ℕ) :
    (U.map fun v => (π v)^r).sum = (V.map fun v => (π v)^r).sum := by
  have hx (T : Multiset R) (h : T.card=U.card) :
      ∃ x : Fin U.card → R, univ.val.map x = T := by
    rw [← h,← Multiset.length_toList T]
    exact ⟨T.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩
  obtain ⟨x,h₁⟩ := hx U rfl
  obtain ⟨y,h₂⟩ := hx V he.symm
  have hf (T : Multiset R) (f : Fin U.card → R) (ht : univ.val.map f=T) :
      (packet T 1).map π=Moments.rootsPoly (fun i => -π (f i)) := by
    rw [packet,← ht,Polynomial.map_multiset_prod,Multiset.map_map,Multiset.map_map]
    simp only [Function.comp_def,map_one,mul_one,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_X,add_comm]
    change _ = ∏ i, (X-C (-π (f i)))
    simp only [map_neg,sub_neg_eq_add]
    rfl
  rw [hf U x h₁,hf V y h₂] at hv
  have hp : Moments.power (fun i => -π (x i)) r = Moments.power (fun i => -π (y i)) r := by
    apply Moments.power_of_elem
    intro i _
    by_cases hi : i ≤ U.card
    · have e := congrArg (fun P : S[X] => P.coeff (U.card-i)) hv
      simp only [Moments.rootsPoly_coeff _ (Nat.sub_le U.card i),Nat.sub_sub_self hi] at e
      exact (isUnit_one.neg.pow i).mul_right_inj.mp e
    rw [Moments.elem_vanish _ (by simpa using Nat.lt_of_not_ge hi),
      Moments.elem_vanish _ (by simpa using Nat.lt_of_not_ge hi)]
  have hn (v : R) : (-π v)^r=(-1:S)^r*(π v)^r := by rw [neg_pow]
  simp only [Moments.power,hn,← Finset.mul_sum] at hp
  conv_lhs => rw [← h₁,Multiset.map_map]
  conv_rhs => rw [← h₂,Multiset.map_map]
  exact (isUnit_one.neg.pow r).mul_right_inj.mp hp


theorem multiply_agree (hs : Agree n (A-B) (F-G))
    (hp : Agree w F G) (hd : Agree j B G) (hn : n ≤ w+j) :
    Agree n (A*G) (F*B) := by
  have ht := ((agree_sub.mpr hp).vanish_mul (agree_sub.mpr hd)).mono hn
  have h₁ := (agree_sub.mpr hs).vanish_left G
  rw [← agree_sub,show A*G-F*B=((A-B)-(F-G))*G+ -((F-G)*(B-G)) by ring]
  exact h₁.vanish_add ht.vanish_neg

set_option maxHeartbeats 500000 in
theorem double_newton {f f' : RTree → R} (hb : Starts 0 B)
    (hs : ∀ z : ℚ, z ≠ 1 →
      Agree n (product (fun x => f' x+scalar z*B) l - product (fun x => f' x+scalar z*B) h)
        (product (fun x => f x+scalar z*B) l - product (fun x => f x+scalar z*B) h))
    (hp : ∀ z : ℚ, Agree w (product (fun x => f x+scalar z*B) l)
      (product (fun x => f x+scalar z*B) h))
    (hd : ∀ x ∈ h, Agree j (f' x) (f x)) (hn : n ≤ w+j) (r : ℕ) :
    Agree n (bracket l h (fun x => f' x ^ r)) (bracket l h (fun x => f x ^ r)) := by
  let U := l.map f' + h.map f
  let V := l.map f + h.map f'
  have he : U.card=V.card := by simp [U,V]
  have hv (z : ℚ) (hz : z ≠ 1) :
      Agree n ((packet U B).eval (scalar z)) ((packet V B).eval (scalar z)) := by
    let c := scalar z*B
    have hx : Agree j (product (fun x => f' x + c) h) (product (fun x => f x+c) h) := by
      unfold product
      rw [← jet_eq,map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x h => jet_eq.mpr ?_)
      exact (hd _ h).add (Agree.refl _ _)
    rw [packet_eval,packet_eval]
    simp only [U,V,Multiset.map_add,Multiset.prod_add,Multiset.map_map,Function.comp_def]
    exact multiply_agree (hs z hz) (hp z) hx hn
  have hm : (packet U 1).map (jet n).toRingHom = (packet V 1).map (jet n).toRingHom := by
    ext i : 2
    rw [coeff_map,coeff_map];exact jet_eq.mpr (packet_agree hb hv i)
  have h₀ := packet_newton (S:=Jet n) (jet n).toRingHom he hm r
  simp only [U,V,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Function.comp_def,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] at h₀
  rw [bracket,bracket,← jet_eq,map_sub,map_sub]
  simp only [map_multiset_sum,Multiset.map_map,Function.comp_def,map_pow]
  rw [sub_eq_sub_iff_add_eq_add]
  exact h₀

end StanleyM3.Gamma
