import AnclGraph

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

variable [DecidableEq β]

theorem Clique.neighbors_exact (q : Clique V Adj Q) (h : Subcubic V Adj) (i : x ∈ Q) :
    neighbors V Adj x = Q.erase x := by
  symm
  apply eq_of_subset_of_card_le
  · intro y j
    obtain ⟨d,k⟩ := mem_erase.mp j
    exact mem_neighbors.mpr ⟨q.1 k,q.2.2 _ i _ k d.symm⟩
  rw [card_erase_of_mem i,q.2.1]
  exact h.bound x (q.1 i)

theorem Clique.closed (q : Clique V Adj Q) (h : Subcubic V Adj) (i : x ∈ Q)
    (j : y ∈ V) (l : Adj x y) : y ∈ Q := by
  have t := mem_neighbors.mpr ⟨j,l⟩
  rw [q.neighbors_exact h i] at t
  exact (mem_erase.mp t).2

theorem Clique.at_vertex (q : Clique V Adj Q) (h : Subcubic V Adj) (i : x ∈ Q) :
    Q = insert x (neighbors V Adj x) := by
  rw [q.neighbors_exact h i,insert_erase i]

theorem Clique.unique (q : Clique V Adj Q) (t : Clique V Adj W) (h : Subcubic V Adj)
    (i : x ∈ Q) (j : x ∈ W) : Q = W :=
  (q.at_vertex h i).trans (t.at_vertex h j).symm

theorem Clique.disjoint (q : Clique V Adj Q) (t : Clique V Adj W) (h : Subcubic V Adj)
    (n : Q ≠ W) : Disjoint Q W :=
  disjoint_left.mpr fun _ i j => n (q.unique t h i j)

omit [DecidableEq β] in
def cliques (V : Finset β) (Adj : β → β → Prop) : Finset (Finset β) := by
  classical
  exact V.powerset.filter (Clique V Adj)

omit [DecidableEq β] in
theorem mem_cliques : Q ∈ cliques V Adj ↔ Clique V Adj Q := by
  classical
  exact ⟨fun i => (mem_filter.mp i).2,fun q => mem_filter.mpr ⟨mem_powerset.mpr q.1,q⟩⟩

theorem Ordinary.union_cliques :
    Ordinary V Adj ∪ (cliques V Adj).biUnion id = V := by
  ext x
  simp only [mem_union,mem_ordinary,mem_biUnion,mem_cliques,id_eq]
  by_cases e : ∃ t, Clique V Adj t ∧ x ∈ t
  · obtain ⟨t,c,i⟩ := e
    exact iff_of_true (.inr ⟨_,c,i⟩) (c.1 i)
  exact ⟨fun z => z.elim And.left (fun h => (e h).elim),
    fun u => .inl ⟨u,fun t c i => e ⟨_,c,i⟩⟩⟩

end Sauer.Anchors
