import AnclColour
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- The selected pairs for the balancing step will form the underlying
graph of an orientation of outdegree at most one. -/
theorem one_in (L : V.Nonempty)
    (bound : ∀ x ∈ V, (neighbors V Adj x).card ≤ 1) :
    ∃ x ∈ V, (neighbors V (fun y z => Adj z y) x).card ≤ 1 := by
  classical
  have above (x : β) : V.bipartiteAbove Adj x = neighbors V Adj x := by
    ext y
    rw [mem_bipartiteAbove,mem_neighbors]
  have below (x : β) :
      V.bipartiteBelow Adj x = neighbors V (fun y z => Adj z y) x := by
    ext y
    rw [mem_bipartiteBelow,mem_neighbors]
  by_contra! h
  have s : ∑ x ∈ V, (V.bipartiteAbove Adj x).card ≤ ∑ _x ∈ V, 1 :=
    sum_le_sum fun x i => by rw [above];exact bound x i
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow Adj] at s
  have t : ∑ _x ∈ V, 2 ≤ ∑ x ∈ V, (V.bipartiteBelow Adj x).card :=
    sum_le_sum fun x i => by rw [below];exact h x i
  have q := t.trans s
  simp at q
  have := card_pos.mpr L
  omega

def eitherWay (Adj : β → β → Prop) (x y : β) := Adj x y ∨ Adj y x

theorem functional (V : Finset β) (Adj : β → β → Prop)
    (r : ∀ x ∈ V, ¬Adj x x) (bound : ∀ x ∈ V, (neighbors V Adj x).card ≤ 1) :
    Colourable V (eitherWay Adj) := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases g : V.Nonempty
    · obtain ⟨x,i,h⟩ := one_in g bound
      have m := ih _ (erase_ssubset i)
        (fun _ k => r _ (mem_of_mem_erase k))
        (fun y k => (card_le_card (neighbors_mono (erase_subset x V))).trans
          (bound y (mem_of_mem_erase k)))
      have sub : neighbors V (eitherWay Adj) x ⊆
          neighbors V Adj x ∪ neighbors V (fun y z => Adj z y) x := by
        intro y j
        obtain ⟨a,u|u⟩ := mem_neighbors.mp j
        · exact mem_union_left _ (mem_neighbors.mpr ⟨a,u⟩)
        · exact mem_union_right _ (mem_neighbors.mpr ⟨a,u⟩)
      have t := (card_le_card sub).trans (card_union_le _ _)
      have := bound x i
      exact extend_colour (fun _ _ _ _ l => Or.symm l)
        (fun y k l => l.elim (r y k) (r y k)) m (by omega)
    exact ⟨fun _ => 0,fun _ i => (g ⟨_,i⟩).elim⟩

end Sauer.Anchors
