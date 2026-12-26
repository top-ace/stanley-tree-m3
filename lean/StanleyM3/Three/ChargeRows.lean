module
public import StanleyM3.Three.ChargeOrder

/-! The sum of cross orders does not depend on the chosen row on
either side. Comparing the sums at costs zero and one counts all
opposite occurrences of the row's segment type. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem cross_order (f : RTree → R[X]) (x : RTree) (h : Multiset RTree)
    (hn : HighCol.cross f h x ≠ 0) :
    (HighCol.cross f h x).natTrailingDegree =
      (h.map fun y => (f y-f x).natTrailingDegree).sum := by
  induction h using Multiset.induction_on with
  | empty => simp [HighCol.cross]
  | cons y h ih =>
    rw [HighCol.cross_cons] at hn
    rw [HighCol.cross_cons,natTrailingDegree_mul (left_ne_zero_of_mul hn)
      (right_ne_zero_of_mul hn),ih (right_ne_zero_of_mul hn),Multiset.map_cons,Multiset.sum_cons]

theorem charged_ne (p : Record q) (hx : x ∈ l) (hy : y ∈ h) (e : ℕ) :
    charged p e y ≠ charged p e x := by
  intro hh
  have he := congrArg (eval 1) hh
  rw [charged,HighCol.scaled,HighCol.scaled,cost_eval,cost_eval] at he
  have ht := (q.genuine hx).ne
  exact ht (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y,hy,sub_eq_zero.mpr he⟩))

theorem charge_rows (tr : Trail q true p) (e : ℕ) :
    ∃ w, (∀ x ∈ l, (h.map (chargeOrder p e x)).sum = w) ∧
      (∀ y ∈ h, (l.map fun x => chargeOrder p e x y).sum = w) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let b := (charged p e x).coeff 0
  have hb : layer b 0 ≠ 0 := (cost_constant (levy p e)
    (F := tailQ x) (by rw [tail_prefix (x := x) rfl _ x.order_pos,P_zero])).trans_ne one_ne_zero
  have he (y) (hy : y ∈ l+h) : (charged p e y).coeff 0 = b := by
    have h₀ := X_pow_dvd_iff.mp (levy_one tr hx' hy e) 0 (by decide)
    rw [← charge_diff p hx' hy,coeff_sub,sub_eq_zero] at h₀
    exact h₀
  obtain ⟨w,hl,hr⟩ := HighCol.rows_of_pair q.toPair (cost_graded (levy p e))
    (fun _ hx _ hy => charged_ne p hx hy e) hb he
  refine ⟨w,fun y hy => ?_,fun y hy => ?_⟩
  · exact (cross_order _ _ _ (hl.nonzero y hy)).symm.trans (hl.order y hy)
  have hh := (cross_order _ _ _ (hr.nonzero y hy)).symm.trans (hr.order y hy)
  rw [← hh]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro z _
  change (charged p e y - charged p e z).natTrailingDegree =
    (charged p e z-charged p e y).natTrailingDegree
  rw [← neg_sub,natTrailingDegree_neg]

theorem tally {S : Type} [DecidableEq S] (f : RTree → S) (F G : RTree → ℕ)
    (l : Multiset RTree) (b : S) (he : ∀ x ∈ l, G x = F x + if b = f x then 0 else 1) :
    (l.map G).sum + (l.map f).count b = (l.map F).sum + l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    have h₀ := he x (Multiset.mem_cons_self ..)
    have h₁ := ih fun _ hz => he _ (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
      Multiset.count_cons,Multiset.card_cons,h₀]
    split <;> omega

theorem equal_count (tr : Trail q true p) (hb : k < p.b) :
    ∃ d, (∀ x ∈ l, (h.map p.seg).count (p.seg x) = d) ∧
      (∀ y ∈ h, (l.map p.seg).count (p.seg y) = d) := by
  obtain ⟨n,hl,hr⟩ := charge_rows tr 0
  obtain ⟨r,hl',hr'⟩ := charge_rows tr 1
  refine ⟨n+3-r,fun x hx => ?_,fun y hy => ?_⟩
  · have h₀ := tally p.seg (chargeOrder p 0 x) (chargeOrder p 1 x) h (p.seg x)
      (fun _ hy => charge_shift tr hb hx hy)
    rw [hl x hx,hl' x hx,q.lenR] at h₀
    omega
  have h₀ := tally p.seg (fun x => chargeOrder p 0 x y) (fun x => chargeOrder p 1 x y)
    l (p.seg y) (fun _ hx => by rw [charge_shift tr hb hx hy,eq_comm (a := p.seg y)])
  rw [hr y hy,hr' y hy,q.lenL] at h₀
  omega

end StanleyM3.Three

