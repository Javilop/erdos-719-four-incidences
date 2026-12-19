import AnclGraph

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

theorem unused (C : Finset (Fin 3)) (n : C.card < 3) : ∃ c, c ∉ C := by
  by_contra! h
  have hc := card_le_card (show (univ : Finset (Fin 3)) ⊆ C from fun i _ => h i)
  simp at hc
  omega

theorem fit (i j k l : Fin 3) (e : i = j ↔ k = l) :
    ∃ p : Fin 3 → Fin 3, Function.Injective p ∧ p i = k ∧ p j = l := by
  let q := Equiv.swap i k
  let p := q.trans (Equiv.swap (q j) l)
  have ik : q i = k := Equiv.swap_apply_left i k
  refine ⟨p,p.injective,?_,Equiv.swap_apply_left (q j) l⟩
  change Equiv.swap (q j) l (q i) = k
  rw [ik]
  by_cases a : k = l
  · rw [← e.mpr a,ik,a]
    exact Equiv.swap_apply_left _ _
  exact Equiv.swap_apply_of_ne_of_ne (fun eq => a (e.mp (q.injective (ik.trans eq)))) a

variable [DecidableEq β]

theorem repaint (s : ∀ u ∈ V, ∀ v ∈ V, Adj u v → Adj v u)
    (r : ∀ u ∈ V, ¬Adj u u) (h : Proper (V.erase x) Adj f) {c : Fin 3}
    (w : c ∉ (neighbors V Adj x).image f) :
    Proper V Adj (Function.update f x c) := by
  intro u i v j l
  by_cases a : u = x
  · subst u
    have d : v ≠ x := fun q => r x i (q ▸ l)
    rw [Function.update_self,Function.update_of_ne d]
    exact fun e => w (mem_image.mpr ⟨v,mem_neighbors.mpr ⟨j,l⟩,e.symm⟩)
  rw [Function.update_of_ne a]
  by_cases b : v = x
  · subst v
    rw [Function.update_self]
    exact fun e => w (mem_image.mpr ⟨u,mem_neighbors.mpr ⟨i,s u i x j l⟩,e⟩)
  rw [Function.update_of_ne b]
  exact h u (mem_erase.mpr ⟨a,i⟩) v (mem_erase.mpr ⟨b,j⟩) l

theorem extend_colour (s : ∀ u ∈ V, ∀ v ∈ V, Adj u v → Adj v u)
    (r : ∀ u ∈ V, ¬Adj u u) (h : Colourable (V.erase x) Adj)
    (n : (neighbors V Adj x).card < 3) : Colourable V Adj := by
  obtain ⟨p,g⟩ := h
  obtain ⟨c,w⟩ := unused _ (lt_of_le_of_lt (show ((neighbors V Adj x).image p).card ≤ _ from card_image_le) n)
  exact ⟨_,repaint s r g w⟩

end Sauer.Anchors
