import AnclSpokes

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

theorem Spokes.at_face (q : Spokes M F row face Q B i j) (u : x ∈ Q) :
    a ∈ face x ↔ a = i x ∨ a ∈ B := by rw [q.named _ u,mem_insert]

theorem Spokes.at_row (q : Spokes M F row face Q B i j) (u : x ∈ Q) :
    a ∈ row x ↔ a = j x ∨ a = i x ∨ a ∈ B := by
  rw [q.owner _ u,mem_insert,q.at_face u]

theorem Spokes.spine (q : Spokes M F row face Q B i j) (u : x ∈ Q) : B ⊆ row x :=
  fun _ a => (q.at_row u).2 (.inr (.inr a))

theorem Spokes.outer (q : Spokes M F row face Q B i j) (u : x ∈ Q) :
    i x ∈ row x ∧ j x ∈ row x ∧ i x ≠ j x ∧ i x ∉ B ∧ j x ∉ B := by
  have t := q.tail _ u
  simp only [mem_insert,not_or] at t
  exact ⟨(q.at_row u).2 (.inr (.inl rfl)),(q.at_row u).2 (.inl rfl),
    Ne.symm t.1,q.tip _ u,t.2⟩

theorem Spokes.away (q : Spokes M F row face Q B i j) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : x ∈ Q) (v : y ∈ Q) (n : x ≠ y)
    (p : a ∈ row x) (t : a ∉ B) : a ∉ row y := by
  intro k
  apply n
  apply q.distinct u v
  apply m.2.1 _ (q.member _ u) _ (q.member _ v)
  exact touching_face (by rw [sz _ (m.1 (q.member _ u)),sz _ (m.1 (q.member _ v))])
    (C := insert a B) (by rw [card_insert_of_notMem t,q.two,sz _ (m.1 (q.member _ u))])
    (insert_subset p (q.spine u)) (insert_subset k (q.spine v))

theorem Spokes.disjoint (q : Spokes M F row face Q B i j) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : x ∈ Q) (v : y ∈ Q) (n : x ≠ y) :
    i x ≠ i y ∧ i x ≠ j y ∧ j x ≠ i y ∧ j x ≠ j y := by
  obtain ⟨a,b,_,c,d⟩ := q.outer u
  obtain ⟨e,f,_⟩ := q.outer v
  have t := q.away m sz u v n a c
  have r := q.away m sz u v n b d
  exact ⟨fun l => t (l.symm ▸ e),fun l => t (l.symm ▸ f),
    fun l => r (l.symm ▸ e),fun l => r (l.symm ▸ f)⟩

theorem Spokes.fresh_tail (q : Spokes M F row face Q B i j) (u : x ∈ Q)
    (p : Private M F (row x) P) : j x ∈ P := by
  obtain ⟨d,k,n,e⟩ := q.fresh _ u
  have l : d ∉ face x := by rw [e];simp
  have g : d = j x := ((mem_insert.mp ((q.owner _ u) ▸ k :
    d ∈ insert (j x) (face x))).resolve_right l)
  exact g ▸ (Classical.byContradiction fun z => n (marked.mpr ⟨k,_,p,z⟩) : d ∈ P)

theorem Spokes.join (q : Spokes M F row face Q B i j) (u : x ∈ Q) (v : y ∈ Q)
    (n : x ≠ y) :
    Connector M F (row x) (row y) (insert (i x) (insert (i y) B)) := by
  have k := q.link _ u _ v n
  have e : face x ∪ face y = insert (i x) (insert (i y) B) := by
    ext a
    simp only [mem_union,q.at_face u,q.at_face v,mem_insert]
    grind
  exact e ▸ k

end Sauer.Anchors
