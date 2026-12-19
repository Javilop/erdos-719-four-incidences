import AnclSwitch

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

variable [DecidableEq β]

/-- Every edge stays on one of the two sides. The common terminals
are not adjacent. -/
structure Split (V : Finset β) (Adj : β → β → Prop) (a b : β) (X Y : Finset β) : Prop where
  cover : X ∪ Y = V
  common : X ∩ Y = {a,b}
  distinct : a ≠ b
  free : ¬Adj a b
  side : ∀ x ∈ V, ∀ y ∈ V, Adj x y → (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)

theorem Split.flip (h : Split V Adj a b X Y) : Split V Adj a b Y X :=
  ⟨(union_comm _ _).trans h.cover,(inter_comm _ _).trans h.common,h.distinct,h.free,
    fun _ i _ j l => (h.side _ i _ j l).symm⟩

theorem Split.left (h : Split V Adj a b X Y) : X ⊆ V :=
  h.cover ▸ (subset_union_left : X ⊆ X ∪ Y)

theorem Split.one (h : Split V Adj a b X Y) : a ∈ X :=
  (mem_inter.mp (show a ∈ X ∩ Y by rw [h.common];simp)).1

theorem Split.two (h : Split V Adj a b X Y) : b ∈ X :=
  (mem_inter.mp (show b ∈ X ∩ Y by rw [h.common];simp)).1

theorem Split.patch (h : Split V Adj a b X Y)
    (u : Proper X Adj f) (v : Proper Y Adj g)
    (eq : f a = f b ↔ g a = g b) : Colourable V Adj := by
  obtain ⟨p,inj,ea,eb⟩ := fit _ _ _ _ eq
  let c (x : β) := if x ∈ X then p (f x) else g x
  have ag (x) (i : x ∈ Y) : c x = g x := by
    by_cases j : x ∈ X
    · simp only [c,if_pos j]
      have m := mem_inter.mpr ⟨j,i⟩
      rw [h.common] at m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact ea
      · exact eb
    exact if_neg j
  refine ⟨c,?_⟩
  intro x i y j l
  rcases h.side x i y j l with ⟨r,t⟩|⟨r,t⟩
  · simp only [c,if_pos r,if_pos t]
    exact fun e => u _ r _ t l (inj e)
  rw [ag _ r,ag _ t]
  exact v _ r _ t l

theorem Split.align (h : Split V Adj a b X Y) (s : Subcubic V Adj)
    (u : Colourable X Adj) (v : Colourable Y Adj)
    (r : (neighbors X Adj a).card ≤ 1) (t : (neighbors X Adj b).card ≤ 1) :
    Colourable V Adj := by
  obtain ⟨g,j⟩ := v
  by_cases e : g a = g b
  · have na : ¬Adj b a := fun l =>
      h.free (s.symm _ (h.left h.two) _ (h.left h.one) l)
    obtain ⟨f,z,d⟩ := together (s.sub h.left) u h.distinct na r t
    exact h.patch z j (iff_of_true d e)
  obtain ⟨f,z,d⟩ := separate_left (s.sub h.left) u h.distinct r
  exact h.patch z j (iff_of_false d e)

end Sauer.Anchors
