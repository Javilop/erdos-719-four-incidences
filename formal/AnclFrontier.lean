import AnclExtension

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

variable [DecidableEq β]

/-- The maximal region can grow towards either end of any edge of
the remaining graph. A nontrivial remainder would give a two-cut. -/
theorem Last.finish (h : Last V Adj a b W) (s : Critical V Adj) (k : W.Nonempty)
    (u : a ∈ V) (v : b ∈ V) (d : a ≠ b) (n : ¬Adj a b)
    (m : ∀ X, Last V Adj a b X → X.card ≤ W.card) : False := by
  let X := insert a (insert b W)
  let Y := V \ W
  have xx : X ⊆ V := insert_subset u (insert_subset v h.inside)
  have xc : X ⊂ V := by
    refine ⟨xx,fun i => ?_⟩
    refine s.bad (h.extend (fun _ => 0) ?_ rfl)
    have pair (x) (g : x ∈ V \ W) : x = a ∨ x = b := by
      obtain ⟨r,t⟩ := mem_sdiff.mp g
      have := i r
      simp only [X,mem_insert,t,or_false] at this
      exact this
    intro x g y j l
    have r := pair x g
    have t := pair y j
    have f := s.graph.irrefl x (mem_sdiff.mp g).1
    have nn : ¬Adj b a := fun e => n (s.graph.symm _ v _ u e)
    grind
  have yc : Y ⊂ V := by
    obtain ⟨x,j⟩ := k
    exact ⟨sdiff_subset,fun i => (mem_sdiff.mp (i (h.inside j))).2 j⟩
  have edge (x) (i : x ∈ V) (y) (j : y ∈ W) (l : Adj x y) : x ∈ X := by
    by_contra t
    simp only [X,mem_insert,not_or] at t
    have e := m _ (h.grow s.graph i j (Ne.symm t.1) (Ne.symm t.2.1) l)
    rw [card_insert_of_notMem t.2.2] at e
    omega
  have f : Split V Adj a b X Y := by
    refine ⟨?_,?_,d,n,?_⟩
    · refine Subset.antisymm (union_subset xx yc.1) ?_
      intro x i
      by_cases j : x ∈ W
      · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem j))
      exact mem_union_right _ (mem_sdiff.mpr ⟨i,j⟩)
    · ext x
      simp only [X,Y,mem_inter,mem_insert,mem_sdiff,mem_singleton]
      have := h.outA
      have := h.outB
      grind
    intro x i y j l
    by_cases p : x ∈ W
    · exact .inl ⟨mem_insert_of_mem (mem_insert_of_mem p),
        edge _ j _ p (s.graph.symm _ i _ j l)⟩
    by_cases q : y ∈ W
    · exact .inl ⟨edge _ i _ q l,mem_insert_of_mem (mem_insert_of_mem q)⟩
    exact .inr ⟨mem_sdiff.mpr ⟨i,p⟩,mem_sdiff.mpr ⟨j,q⟩⟩
  exact s.bad (f.colour s.graph (s.minimal _ xc) (s.minimal _ yc))

end Sauer.Anchors
