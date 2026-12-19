import AnclPatch

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

variable [DecidableEq β]

theorem Split.sum (h : Split V Adj a b X Y) (s : Subcubic V Adj)
    (j : x = a ∨ x = b) :
    (neighbors X Adj x).card + (neighbors Y Adj x).card ≤ 3 := by
  have va := h.left h.one
  have vb := h.left h.two
  have vx : x ∈ V := j.elim (fun d => d.symm ▸ va) (fun d => d.symm ▸ vb)
  have sep : Disjoint (neighbors X Adj x) (neighbors Y Adj x) := by
    refine disjoint_left.mpr ?_
    intro z z₁ z₂
    obtain ⟨i,u⟩ := mem_neighbors.mp z₁
    have m := mem_inter.mpr ⟨i,(mem_neighbors.mp z₂).1⟩
    rw [h.common] at m
    simp only [mem_insert,mem_singleton] at m
    have t := h.free
    have p : ¬Adj b a := fun l => t (s.symm _ vb _ va l)
    have := s.irrefl x vx
    grind
  rw [← card_union_of_disjoint sep]
  exact (card_le_card (union_subset (neighbors_mono h.left)
    (neighbors_mono h.flip.left))).trans (s.bound _ vx)

/-- A subcubic graph split along a nonedge is three-colourable as
soon as both sides are. Either one side permits both patterns, or
both sides permit different colours at the terminals. -/
theorem Split.colour (h : Split V Adj a b X Y) (s : Subcubic V Adj)
    (u : Colourable X Adj) (v : Colourable Y Adj) : Colourable V Adj := by
  have m := h.sum s (.inl rfl)
  have n := h.sum s (.inr rfl)
  by_cases d : (neighbors X Adj a).card ≤ 1 ∧ (neighbors X Adj b).card ≤ 1
  · exact h.align s u v d.1 d.2
  by_cases e : (neighbors Y Adj a).card ≤ 1 ∧ (neighbors Y Adj b).card ≤ 1
  · exact h.flip.align s v u e.1 e.2
  obtain ⟨f,z,p⟩ := separate (s.sub h.left) u h.distinct (by omega)
  obtain ⟨g,w,q⟩ := separate (s.sub h.flip.left) v h.distinct (by omega)
  exact h.patch z w (iff_of_false p q)

structure Critical (V : Finset β) (Adj : β → β → Prop) : Prop where
  graph : Subcubic V Adj
  bad : ¬Colourable V Adj
  minimal : ∀ X ⊂ V, Colourable X Adj

theorem Critical.cubic (h : Critical V Adj) (i : x ∈ V) :
    (neighbors V Adj x).card = 3 := by
  have n := h.graph.bound x i
  by_contra e
  exact h.bad (extend_colour h.graph.symm h.graph.irrefl
    (h.minimal _ (erase_ssubset i)) (by omega))

theorem Critical.wedge (h : Critical V Adj) (free : ∀ Q, ¬Clique V Adj Q) :
    ∃ z ∈ V, ∃ a ∈ V, ∃ b ∈ V, Adj z a ∧ Adj z b ∧ a ≠ b ∧ ¬Adj a b := by
  obtain ⟨z,i⟩ := (show V.Nonempty from by
    by_contra n
    exact h.bad ⟨fun _ => 0,fun _ j => (n ⟨_,j⟩).elim⟩)
  let N := neighbors V Adj z
  have sub : N ⊆ V := fun _ j => (mem_neighbors.mp j).1
  have nz : z ∉ N := fun g => h.graph.irrefl z i (mem_neighbors.mp g).2
  by_contra! no
  apply free (insert z N)
  refine ⟨insert_subset i sub,?_,?_⟩
  · rw [card_insert_of_notMem nz,h.cubic i]
  intro a j b k q
  rcases mem_insert.mp j with rfl|u <;> rcases mem_insert.mp k with rfl|v
  · exact (q rfl).elim
  · exact (mem_neighbors.mp v).2
  · exact h.graph.symm _ i _ (sub u) (mem_neighbors.mp u).2
  · exact no _ i _ (sub u) _ (sub v) (mem_neighbors.mp u).2 (mem_neighbors.mp v).2 q

end Sauer.Anchors
