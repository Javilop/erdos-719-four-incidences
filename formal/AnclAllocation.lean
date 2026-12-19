import AnclReservation

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {J : Finset α} {k l z' : α} {r : α → β} {wing : α → Finset α} {gap peak : α → α}
variable {X X' : Family α}
open Sauer.Products
theorem Taper.reserve (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (c : Present Q face X) (v : marks M F (row w) = ∅)
    (h : 3 ≤ (spotted M F row Q).card) :
    ∃ S, Reservation M F (row w) B J (i w) (j w) (j ∘ r) wing S X := by
  obtain ⟨S,u⟩ := q.scene m sz
  refine ⟨S,u,v,?_,?_,?_⟩
  · intro a t
    rw [← q.join_at t]
    exact c _ q.root _ (q.here t) (q.different _ t).symm
  · intro a l b g n
    have d := c _ (q.here l) _ (q.here g) (q.dist l g n)
    rwa [q.join_bar (q.here l) (q.here g),q.index _ l,q.index _ g] at d
  intro a t
  change ∃ b s, Hub M F (bar B a (j (r a))) X b s
  rw [← q.row_at t]
  apply q.toDirect.hub m sz h c
  exact mem_spotted.mpr ⟨q.here t,private_mark m sz (q.member _ (q.here t))
    (q.position _ t).privateAt⟩

theorem Direct.allocate (q : Direct M F row face Q) (m : MaximalSize F M) (sz : Uniform 4 F)
    (c : Present Q face X) (h : (spotted M F row Q).card = 3)
    (l : w ∈ Q) (v : marks M F (row w) = ∅) :
    ∃ B J e d z wing S, Reservation M F (row w) B J e d z wing S X := by
  classical
  have eq : spotted M F row Q = Q.erase w := by
    apply eq_of_subset_of_card_le
    · intro x u
      obtain ⟨f,n⟩ := mem_spotted.mp u
      refine mem_erase.mpr ⟨?_,f⟩
      intro g
      rw [g,v] at n
      exact not_nonempty_empty n
    rw [card_erase_of_mem l,q.size,h]
  obtain ⟨B,i,j,g⟩ := q.spokes m sz
  have full : ∀ x ∈ Q, x ≠ w → (marks M F (row x)).Nonempty := by
    intro x u n
    exact (mem_spotted.mp (eq.symm ▸ (mem_erase.mpr ⟨n,u⟩ : x ∈ Q.erase w))).2
  obtain ⟨J,r,wing,gap,peak,k⟩ := g.taper m sz l full
  obtain ⟨S,p⟩ := k.reserve m sz c v h.ge
  exact ⟨_,_,_,_,_,_,_,p⟩

end Sauer.Anchors
