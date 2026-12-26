module
public import StanleyM3.M3.Rows
public import StanleyM3.Connected.Test
@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem sum_tail_expansion (ha : ∀ x ∈ l, x.order = a) :
    (l.map tailQ).sum = (l.map P).sum + complete a (l.map P).sum - l.card • p a := by
  rw [← Connected.sum_U ha]
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons x l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,add_smul,one_smul]
    rw [ih (fun y hy => ha y (by simp [hy])),tailQ,Q_eq,ha _ (by simp)]
    ring

variable (q : Pair a m s l h u v)
include q

theorem Pair.second :
    Agree (s+1) ((l.map tailQ).sum * forest u) ((h.map tailQ).sum * forest v) := by
  have hp := q.three
  have hL := marked_second q.left (by rw [q.lenL];omega)
  have hR := marked_second q.right (by rw [q.lenR];omega)
  rw [q.lenL] at hL
  rw [q.lenR] at hR
  have e := q.interval.marked a (m-1)
  rw [marked_product q.smallL,marked_product q.smallR,hL,hR,mul_comm a,
    show (m-1)*a+s+1-(m-1)*a=s+1 by omega] at e
  exact e

theorem Pair.big_first (he : u = v) :
    (l.map P).sum ≠ (h.map P).sum ∧ first ((l.map P).sum-(h.map P).sum) < a := by
  have hn := Connected.sum_P_ne q.maximal q.eqU (congrArg forest he)
    (fun e => q.diff (by simpa using congrArg children e))
  refine ⟨hn,?_⟩
  by_contra! bad
  exact hn ((agree_sub.mp ((starts (sub_ne_zero.mpr hn)).1.mono bad)).eq_of_bound
    (sum_P_degree q.left q.pos) (sum_P_degree q.right q.pos))

theorem Pair.small_first (he : u ≠ v) :
    forest u ≠ forest v ∧ first (forest u-forest v) < s ∧ first (forest u-forest v) < a := by
  have hn : forest u ≠ forest v := fun h => he (forest_injective h)
  have heq := agree_sub.mp (starts (sub_ne_zero.mpr hn)).1
  have hs : first (forest u-forest v) < s := by
    by_contra! ge
    exact he (Connected.forest_prefix (q.totL.trans q.totR.symm) (heq.mono (q.totL.trans_le ge)))
  refine ⟨hn,hs,?_⟩
  by_contra! ge
  have hh : Agree a ((l.map tailQ).sum * forest v) ((h.map tailQ).sum * forest v) :=
    ((Agree.refl _ _).mul (heq.mono ge).symm).trans (q.second.mono (by omega))
  have hp := ((sum_tail_prefix q.left).symm.trans (hh.cancel (forest_start v))).trans
    (sum_tail_prefix q.right)
  have hp' := hp.eq_of_bound (sum_P_degree q.left q.pos) (sum_P_degree q.right q.pos)
  have eq : (l.map tailQ).sum = (h.map tailQ).sum := by
    rw [sum_tail_expansion q.left,sum_tail_expansion q.right,q.lenL,q.lenR,hp']
  have ht : Starts 0 (h.map tailQ).sum := by
    have := q.three
    rw [starts_zero,sum_tail_constant q.right,q.lenR]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hh' := q.second
  rw [eq,mul_comm,mul_comm _ (forest v)] at hh'
  exact he (Connected.forest_prefix (q.totL.trans q.totR.symm)
    ((hh'.cancel ht).mono (by rw [q.totL];omega)))


open scoped Classical
def discrepancy (l h u v : Multiset RTree) : R :=
  if u = v then (l.map P).sum - (h.map P).sum else forest u - forest v

abbrev gap (l h u v : Multiset RTree) : ℕ := first (discrepancy l h u v)

theorem Pair.gap_lt : gap l h u v < a := by
  unfold gap discrepancy
  split
  · exact (q.big_first ‹_›).2
  exact (q.small_first ‹_›).2.2

theorem Pair.gap_swap : gap h l v u = gap l h u v := by
  have hd : discrepancy l h u v ≠ 0 := by
    unfold discrepancy
    split
    · exact sub_ne_zero.mpr (q.big_first ‹_›).1
    exact sub_ne_zero.mpr (q.small_first ‹_›).1
  have he : discrepancy h l v u = -discrepancy l h u v := by
    unfold discrepancy
    by_cases hh : u = v
    · rw [ite_eq_left hh,ite_eq_left hh.symm,neg_sub]
    rw [ite_eq_right hh,ite_eq_right (Ne.symm hh),neg_sub]
  exact (congrArg first he).trans (starts hd).neg.first_eq

end StanleyM3.M3
