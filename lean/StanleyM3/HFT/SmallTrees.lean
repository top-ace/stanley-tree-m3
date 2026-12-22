module
public import StanleyM3.HFT.Integral
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Small
open RTree Polynomial

def t1 : RTree := node (0)
def t2 : RTree := node (t1 ::ₘ 0)
def t3 : RTree := node (t1 ::ₘ t1 ::ₘ 0)
def t4 : RTree := node (t2 ::ₘ 0)
def t5 : RTree := node (t1 ::ₘ t1 ::ₘ t1 ::ₘ 0)
def t6 : RTree := node (t1 ::ₘ t2 ::ₘ 0)
def t7 : RTree := node (t3 ::ₘ 0)
def t8 : RTree := node (t4 ::ₘ 0)
@[simp] theorem order1 : t1.order = 1 := by simp only [t1, order_node, total_zero]
@[simp] theorem order2 : t2.order = 2 := by simp only [t2, order_node, total_cons, total_zero, order1]
@[simp] theorem order3 : t3.order = 3 := by simp only [t3, order_node, total_cons, total_zero, order1]
@[simp] theorem order4 : t4.order = 3 := by simp only [t4, order_node, total_cons, total_zero, order2]
@[simp] theorem order5 : t5.order = 4 := by simp only [t5, order_node, total_cons, total_zero, order1]
@[simp] theorem order6 : t6.order = 4 := by simp only [t6, order_node, total_cons, total_zero, order1, order2]
@[simp] theorem order7 : t7.order = 4 := by simp only [t7, order_node, total_cons, total_zero, order3]
@[simp] theorem order8 : t8.order = 4 := by simp only [t8, order_node, total_cons, total_zero, order4]

theorem uncons {s : Multiset RTree} {n : ℕ} (h : total s ≤ n) :
    s = 0 ∨ ∃ a b, s = a ::ₘ b ∧ a.order ≤ n ∧ total b < n := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a b _ =>
    rw [total_cons] at h
    have := a.order_pos
    exact Or.inr ⟨a,b,rfl,by omega,by omega⟩

theorem forest0 {s : Multiset RTree} (h : total s ≤ 0) : s = 0 := by
  rcases uncons h with e|⟨a,b,_,_,hb⟩
  · exact e
  · omega

theorem class1 (x : RTree) (h : x.order ≤ 1) : x = t1 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 0 := by omega
  rw [forest0 ht]; rfl

theorem forest1 {s : Multiset RTree} (h : total s ≤ 1) :
    s = 0 ∨ s = t1 ::ₘ 0 := by
  rcases uncons h with rfl|⟨a,b,rfl,ha,hb⟩
  · exact Or.inl rfl
  have e := forest0 (s := b) (by omega)
  rcases class1 a ha with rfl
  rcases e with rfl
  exact Or.inr rfl

theorem class2 (x : RTree) (h : x.order ≤ 2) : x = t1 ∨ x = t2 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 1 := by omega
  rcases forest1 ht with rfl|rfl
  all_goals repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr

theorem forest2 {s : Multiset RTree} (h : total s ≤ 2) :
    s = 0 ∨ s = t1 ::ₘ 0 ∨ s = t1 ::ₘ t1 ::ₘ 0 ∨ s = t2 ::ₘ 0 := by
  rcases uncons h with rfl|⟨a,b,rfl,ha,hb⟩
  · exact Or.inl rfl
  have e := forest1 (s := b) (by omega)
  rcases class2 a ha with rfl|rfl <;> rcases e with rfl|rfl
  all_goals first | (simp only [total_cons,total_zero] at h; simp at h; done) | (repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr)

theorem class3 (x : RTree) (h : x.order ≤ 3) : x = t1 ∨ x = t2 ∨ x = t3 ∨ x = t4 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 2 := by omega
  rcases forest2 ht with rfl|rfl|rfl|rfl
  all_goals repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr

theorem forest3 {s : Multiset RTree} (h : total s ≤ 3) :
    s = 0 ∨ s = t1 ::ₘ 0 ∨ s = t1 ::ₘ t1 ::ₘ 0 ∨ s = t2 ::ₘ 0 ∨ s = t1 ::ₘ t1 ::ₘ t1 ::ₘ 0 ∨ s = t1 ::ₘ t2 ::ₘ 0 ∨ s = t3 ::ₘ 0 ∨ s = t4 ::ₘ 0 := by
  rcases uncons h with rfl|⟨a,b,rfl,ha,hb⟩
  · exact Or.inl rfl
  have e := forest2 (s := b) (by omega)
  rcases class3 a ha with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl|rfl
  all_goals try rw [Multiset.cons_swap t2 t1]
  all_goals first | (simp only [total_cons,total_zero] at h; simp at h; done) | (repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr)

theorem class4 (x : RTree) (h : x.order ≤ 4) : x = t1 ∨ x = t2 ∨ x = t3 ∨ x = t4 ∨ x = t5 ∨ x = t6 ∨ x = t7 ∨ x = t8 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 3 := by omega
  rcases forest3 ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr


end StanleyM3.HFT.Small
