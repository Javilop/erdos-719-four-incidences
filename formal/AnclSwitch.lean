import AnclColour

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- If one terminal sees at most one neighbour, there is a colouring
with distinct terminal colours. -/
theorem separate_left (s : Subcubic V Adj) (c : Colourable V Adj)
    (u : a ≠ b) (d : (neighbors V Adj a).card ≤ 1) :
    ∃ f, Proper V Adj f ∧ f a ≠ f b := by
  classical
  obtain ⟨f,h⟩ := c
  have n : ((neighbors V Adj a).image f).card ≤ 1 := card_image_le.trans d
  obtain ⟨w,j⟩ := unused (insert (f b) ((neighbors V Adj a).image f))
    (by have := card_insert_le (f b) ((neighbors V Adj a).image f);omega)
  simp only [mem_insert,not_or] at j
  refine ⟨_,repaint s.symm s.irrefl (h.sub (erase_subset a V)) j.2,?_⟩
  rw [Function.update_self,Function.update_of_ne u.symm]
  exact j.1

theorem separate (s : Subcubic V Adj) (c : Colourable V Adj)
    (u : a ≠ b) (d : (neighbors V Adj a).card ≤ 1 ∨ (neighbors V Adj b).card ≤ 1) :
    ∃ f, Proper V Adj f ∧ f a ≠ f b := by
  rcases d with d|d
  · exact separate_left s c u d
  obtain ⟨f,h,e⟩ := separate_left s c u.symm d
  exact ⟨f,h,e.symm⟩

/-- Two nonadjacent terminals of degree at most one can instead
be given the same colour. -/
theorem together (s : Subcubic V Adj) (c : Colourable V Adj)
    (u : a ≠ b) (na : ¬Adj b a)
    (d : (neighbors V Adj a).card ≤ 1) (e : (neighbors V Adj b).card ≤ 1) :
    ∃ f, Proper V Adj f ∧ f a = f b := by
  classical
  obtain ⟨f,h⟩ := c
  obtain ⟨w,j⟩ := unused (((neighbors V Adj a) ∪ (neighbors V Adj b)).image f)
    (by have t : (((neighbors V Adj a) ∪ (neighbors V Adj b)).image f).card ≤ ((neighbors V Adj a) ∪ (neighbors V Adj b)).card := card_image_le
        have := card_union_le (neighbors V Adj a) (neighbors V Adj b)
        omega)
  rw [image_union] at j
  have p := repaint s.symm s.irrefl (h.sub (erase_subset a V))
    (show w ∉ (neighbors V Adj a).image f from fun g => j (mem_union_left _ g))
  have k : w ∉ (neighbors V Adj b).image (Function.update f a w) := by
    intro g
    obtain ⟨i,t,q⟩ := mem_image.mp g
    rw [Function.update_of_ne (show i ≠ a from fun l => na (l ▸ (mem_neighbors.mp t).2))] at q
    exact j (mem_union_right _ (mem_image.mpr ⟨i,t,q⟩))
  refine ⟨_,repaint s.symm s.irrefl (p.sub (erase_subset b V)) k,?_⟩
  rw [Function.update_of_ne u,Function.update_self,Function.update_self]

end Sauer.Anchors
