import AnclShape
import OrHall

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}

/-- Any mutually avoiding insertions cost at least their number of
rows. Targets may overestimate the rows actually touched. -/
theorem transfer (m : MaximalSize F M) (X Y : Family α)
    (s : X ⊆ F) (p : Packed X) (h : ∀ T ∈ X, contacts M T ⊆ Y) :
    X.card ≤ Y.card := by
  have apart (V) (g : V ∈ M \ Y) (T) (t : T ∈ X) : ¬Touch V T :=
    fun d => (mem_sdiff.mp g).2 (h _ t (in_contact.mpr ⟨(mem_sdiff.mp g).1,d⟩))
  have clean : Disjoint (M \ Y) X :=
    disjoint_left.mpr fun _ g t => apart _ g _ t (self_touch _)
  have both : Packed ((M \ Y) ∪ X) := by
    intro V g T t l
    rcases mem_union.mp g with i|i <;> rcases mem_union.mp t with j|j
    · exact m.2.1 _ (mem_sdiff.mp i).1 _ (mem_sdiff.mp j).1 l
    · exact (apart _ i _ j l).elim
    · exact (apart _ j _ i l.symm).elim
    exact p _ i _ j l
  have b := m.2.2 _ (union_subset (sdiff_subset.trans m.1) s) both
  rw [card_union_of_disjoint clean] at b
  have n := card_sdiff_add_card_inter M Y
  have k := card_le_card (show M ∩ Y ⊆ Y from inter_subset_right)
  omega

/-- Choose distinct unreserved rows for ordinary components from
their selected contacts, as in Section 15. -/
theorem assign [DecidableEq β] (m : MaximalSize F M) (V : Finset β)
    (endpoints : β → Family α) (c : β → Finset α)
    (s : ∀ x ∈ V, c x ∈ F) (h : ∀ x ∈ V, contacts M (c x) ⊆ endpoints x)
    (p : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ¬ Touch (c x) (c y)) :
    ∃ r : β → Finset α, Set.InjOn r V ∧ ∀ x ∈ V, r x ∈ endpoints x := by
  have bound : Enough endpoints V ∅ := by
    intro Q j
    rw [sdiff_empty]
    have inj : Set.InjOn c Q := by
      intro x i y k e
      by_contra n
      exact p _ (j i) _ (j k) n (by rw [e];exact self_touch _)
    rw [← card_image_of_injOn inj]
    apply transfer m
    · exact image_subset_iff.mpr fun x i => s _ (j i)
    · intro U u W w l
      obtain ⟨x,i,rfl⟩ := mem_image.mp u
      obtain ⟨y,k,rfl⟩ := mem_image.mp w
      exact congrArg c (Classical.byContradiction fun n => p _ (j i) _ (j k) n l)
    intro T t R r
    obtain ⟨x,i,rfl⟩ := mem_image.mp t
    exact mem_biUnion.mpr ⟨_,i,h _ (j i) r⟩
  obtain ⟨r,g,v⟩ := bound.assign
  refine ⟨r,fun _ i _ j => v _ i _ j,?_⟩
  intro x i
  obtain ⟨U,u,_,e⟩ := g x i
  exact e.symm ▸ u

end Sauer.Anchors
