import AnclClique

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

variable [DecidableEq β] {B : β → β → Prop}

/-- Only edges meeting Q may be gained. Each vertex of Q can gain
two neighbours outside Q, but an outside vertex can gain only one
inside. This includes moving one end or switching a pairing. -/
structure Redirect (V : Finset β) (Adj B : β → β → Prop) (Q : Finset β) : Prop where
  destroyed : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬B x y
  old : ∀ x ∈ V, x ∉ Q → ∀ y ∈ V, y ∉ Q → B x y → Adj x y
  outward : ∀ x ∈ Q, (neighbors (V \ Q) B x).card ≤ 2
  inward : ∀ y ∈ V, y ∉ Q → (neighbors Q B y).card ≤ 1

theorem Redirect.shrink (h : Redirect V Adj B Q) (q : Clique V Adj Q) :
    cliques V B ⊂ cliques V Adj := by
  obtain ⟨a,i,b,j,d,u⟩ := h.destroyed
  refine ⟨?_,fun g => u ((mem_cliques.mp (g (mem_cliques.mpr q))).2.2 _ i _ j d)⟩
  intro X e
  have t := mem_cliques.mp e
  have ne : X ≠ Q := fun f => u (t.2.2 _ (f.symm ▸ i) _ (f.symm ▸ j) d)
  have w : Disjoint X Q := by
    refine disjoint_left.mpr ?_
    intro x g r
    obtain ⟨y,l,m⟩ := (show ∃ y ∈ X, y ∉ Q from by
      by_contra! p
      exact ne (eq_of_subset_of_card_le p (t.2.1.trans q.2.1.symm).ge))
    have v : X \ Q ⊆ neighbors (V \ Q) B x := by
      intro z p
      obtain ⟨s,k⟩ := mem_sdiff.mp p
      exact mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨t.1 s,k⟩,
        t.2.2 _ g _ s (fun f => k (f ▸ r))⟩
    have z : X ∩ Q ⊆ neighbors Q B y := by
      intro z p
      obtain ⟨s,k⟩ := mem_inter.mp p
      exact mem_neighbors.mpr ⟨k,t.2.2 _ l _ s (fun f => m (f.symm ▸ k))⟩
    have l1 := (card_le_card v).trans (h.outward _ r)
    have l2 := (card_le_card z).trans (h.inward _ (t.1 l) m)
    have r' := card_sdiff_add_card_inter X Q
    have := t.2.1
    omega
  exact mem_cliques.mpr ⟨t.1,t.2.1,fun x k y l r =>
    h.old _ (t.1 k) (disjoint_left.mp w k) _ (t.1 l)
      (disjoint_left.mp w l) (t.2.2 x k y l r)⟩

end Sauer.Anchors
