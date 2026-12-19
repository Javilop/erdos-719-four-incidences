import AnclShape

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}

theorem Positions.face_sub (q : Positions M F row face Q) (i : x ∈ Q) :
    face x ⊆ row x := by
  obtain ⟨d,_,_,e⟩ := q.fresh _ i
  exact e.symm ▸ erase_subset _ _

theorem Positions.face_size (q : Positions M F row face Q) (m : MaximalSize F M)
    (sz : Uniform 4 F) (i : x ∈ Q) : (face x).card = 3 := by
  obtain ⟨d,k,_,e⟩ := q.fresh _ i
  rw [e,card_erase_of_mem k,sz _ (m.1 (q.member _ i))]

theorem Positions.private_ne (q : Positions M F row face Q) (m : MaximalSize F M)
    (sz : Uniform 4 F) (i : x ∈ Q)
    (p : Private M F (row x) P) : ¬face x ⊆ P := by
  obtain ⟨d,k,n,e⟩ := q.fresh _ i
  intro u
  have t : d ∈ P := Classical.byContradiction fun z => n (marked.mpr ⟨k,_,p,z⟩)
  have ss : row x ⊆ P := by
    intro a j
    by_cases b : a = d
    · exact b.symm ▸ t
    exact u (e.symm ▸ mem_erase.mpr ⟨b,j⟩)
  obtain ⟨a,j,k'⟩ := vanish (show (row x).card = P.card from by
    rw [sz _ (m.1 (q.member _ i)),sz _ p.mem])
    (fun z => p.out (z ▸ q.member _ i))
  exact k' (ss j)

theorem Connector.flip (h : Connector M F U N C) : Connector M F N U C :=
  ⟨h.member,h.outside,h.exactRows.trans (pair_comm _ _)⟩

theorem Connector.left (h : Connector M F U N C) : U ∈ M ∧ Touch U C :=
  in_contact.mp (h.exactRows.symm ▸ mem_insert_self _ _)

theorem Connector.only (h : Connector M F U N C) (i : T ∈ M) (l : Touch T C) :
    T = U ∨ T = N := by
  have := in_contact.mpr ⟨i,l⟩
  rw [h.exactRows,mem_insert,mem_singleton] at this
  exact this

theorem Direct.pair (q : Direct M F row face Q) (m : MaximalSize F M)
    (sz : Uniform 4 F) (i : x ∈ Q) (j : y ∈ Q) (n : x ≠ y) :
    (face x ∩ face y).card = 2 := by
  have a := q.toPositions.face_size m sz i
  have b := q.toPositions.face_size m sz j
  have c := sz _ (q.link _ i _ j n).member
  have := card_union_add_card_inter (face x) (face y)
  omega

theorem Direct.touch (q : Direct M F row face Q) (m : MaximalSize F M)
    (sz : Uniform 4 F) (i : x ∈ Q) (j : y ∈ Q) (n : x ≠ y) :
    Touch (face x) (face y) :=
  touching_face ((q.toPositions.face_size m sz i).trans (q.toPositions.face_size m sz j).symm)
    (C := face x ∩ face y) (by rw [q.pair m sz i j n,q.toPositions.face_size m sz i])
    inter_subset_left inter_subset_right

end Sauer.Anchors
