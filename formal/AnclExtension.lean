import AnclSplit

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

variable [DecidableEq β]

/-- A set to be coloured last. The equal-colour condition concerns
the two nonadjacent neighbours of the first vertex put in this set. -/
structure Last (V : Finset β) (Adj : β → β → Prop) (a b : β) (W : Finset β) : Prop where
  inside : W ⊆ V
  outA : a ∉ W
  outB : b ∉ W
  extend : ∀ f, Proper (V \ W) Adj f → f a = f b → Colourable V Adj

theorem Last.start (s : Subcubic V Adj) (k : z ∈ V) (i : a ∈ V) (j : b ∈ V)
    (u : Adj z a) (v : Adj z b) (d : a ≠ b) : Last V Adj a b {z} := by
  refine ⟨singleton_subset_iff.mpr k,?_,?_,?_⟩
  · intro l
    exact s.irrefl z k ((mem_singleton.mp l) ▸ u)
  · intro l
    exact s.irrefl z k ((mem_singleton.mp l) ▸ v)
  intro f h e
  rw [sdiff_singleton_eq_erase] at h
  have ha := mem_neighbors.mpr ⟨i,u⟩
  have hb := mem_neighbors.mpr ⟨j,v⟩
  have r : ((neighbors V Adj z).image f).card < (neighbors V Adj z).card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro eq
    exact d (card_image_iff.mp eq ha hb e)
  obtain ⟨c,w⟩ := unused _ (r.trans_le (s.bound _ k))
  exact ⟨_,repaint s.symm s.irrefl h w⟩

theorem Last.grow (h : Last V Adj a b W) (s : Subcubic V Adj)
    (i : x ∈ V) (j : y ∈ W) (a' : a ≠ x) (b' : b ≠ x) (l : Adj x y) :
    Last V Adj a b (insert x W) := by
  refine ⟨insert_subset i h.inside,?_,?_,?_⟩
  · simpa only [mem_insert,not_or] using And.intro a' h.outA
  · simpa only [mem_insert,not_or] using And.intro b' h.outB
  intro f g t
  have q : V \ insert x W = (V \ W).erase x := by
    ext z
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  rw [q] at g
  have small : neighbors (V \ W) Adj x ⊂ neighbors V Adj x := by
    refine ⟨neighbors_mono sdiff_subset,fun e => ?_⟩
    exact (mem_sdiff.mp (mem_neighbors.mp (e (mem_neighbors.mpr ⟨h.inside j,l⟩))).1).2 j
  have n := (card_lt_card small).trans_le (s.bound x i)
  obtain ⟨c,w⟩ := unused ((neighbors (V \ W) Adj x).image f) (card_image_le.trans_lt n)
  have ss := s.sub (show V \ W ⊆ V from sdiff_subset)
  apply h.extend _ (repaint ss.symm ss.irrefl g w)
  rw [Function.update_of_ne a',Function.update_of_ne b',t]

end Sauer.Anchors
