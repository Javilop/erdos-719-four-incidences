import AnclArrowWing
import AnclTaperScene

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
/-- The S positions of a complete component. -/
def spotted (M F : Family α) (row : β → Finset α) (Q : Finset β) : Finset β := by
  classical
  exact Q.filter fun x => (marks M F (row x)).Nonempty

theorem mem_spotted :
    x ∈ spotted M F row Q ↔ x ∈ Q ∧ (marks M F (row x)).Nonempty := by
  classical
  exact mem_filter

theorem Direct.with_wing (q : Direct M F row face Q) (m : MaximalSize F M) (sz : Uniform 4 F)
    (u : x ∈ spotted M F row Q) : ∃ P d s, Wing M F row Q x P d s := by
  obtain ⟨l,a,h⟩ := mem_spotted.mp u
  obtain ⟨_,P,g,_⟩ := marked.mp h
  obtain ⟨d,s,v⟩ := Sauer.Exchanges.Triples.outside m sz (q.member _ l) g.mem g.out g.hit
  exact ⟨P,d,s,l,g,v⟩

/-- All six connectors of the ordinary component lie in the
specified family of records. -/
def Present (Q : Finset β) (face : β → Finset α) (X : Family α) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → face x ∪ face y ∈ X

theorem Direct.hub (q : Direct M F row face Q) (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : 3 ≤ (spotted M F row Q).card) (c : Present Q face X)
    (u : x ∈ spotted M F row Q) : ∃ a s, Hub M F (row x) X a s := by
  classical
  obtain ⟨y,l,z,t,n⟩ := one_lt_card.mp (show 1 < ((spotted M F row Q).erase x).card by
    rw [card_erase_of_mem u];omega)
  obtain ⟨v,k⟩ := mem_erase.mp l
  obtain ⟨r,j⟩ := mem_erase.mp t
  obtain ⟨P,d,s,p⟩ := q.with_wing m sz u
  obtain ⟨H,e,b,g⟩ := q.with_wing m sz k
  obtain ⟨G,f,a,w⟩ := q.with_wing m sz j
  obtain ⟨B,i,j,t⟩ := q.spokes m sz
  exact ⟨d,s,p.hub g w t m sz v.symm n r (c _ p.here _ g.here v.symm)
    (c _ p.here _ w.here r.symm)⟩

theorem disjoint_positions {Q' : Finset β}
    (p : Direct M F row face Q) (q : Direct M F row face Q')
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Sauer.Products.Apart X X')
    (c : Present Q face X) (c' : Present Q' face X')
    (v : 3 ≤ (spotted M F row Q).card) (v' : 3 ≤ (spotted M F row Q').card) :
    Disjoint ((spotted M F row Q).image row) ((spotted M F row Q').image row) := by
  apply disjoint_left.mpr
  intro W t k
  obtain ⟨x,u,rfl⟩ := mem_image.mp t
  obtain ⟨y,r,e⟩ := mem_image.mp k
  obtain ⟨a,s,h⟩ := p.hub m sz v c u
  obtain ⟨b,t,g⟩ := q.hub m sz v' c' r
  rw [e] at g
  exact h.disjoint g m sz z

end Sauer.Anchors
