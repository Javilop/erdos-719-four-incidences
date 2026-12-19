import AnclTaper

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
theorem Taper.here (q : Taper M F row face Q w B i j J r wing gap peak) (h : a ∈ J) :
    r a ∈ Q := (q.position _ h).here

theorem Taper.dist (q : Taper M F row face Q w B i j J r wing gap peak) (h : a ∈ J) (t : b ∈ J) (n : a ≠ b) :
    r a ≠ r b := fun f => n ((q.index _ h).symm.trans ((congrArg i f).trans (q.index _ t)))

theorem Taper.row_at (q : Taper M F row face Q w B i j J r wing gap peak) (h : a ∈ J) :
    row (r a) = bar B a (j (r a)) := by
  rw [q.owner _ (q.here h),q.named _ (q.here h),q.index _ h,bar]

theorem Taper.join_at (q : Taper M F row face Q w B i j J r wing gap peak) (h : a ∈ J) :
    face w ∪ face (r a) = bar B (i w) a := by
  ext l
  simp only [mem_union,q.named _ q.root,q.named _ (q.here h),q.index _ h,mem_insert,mem_bar]
  grind

theorem Taper.left_out (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : a ∈ J) : j (r a) ∉ J := by
  intro t
  have n : a ≠ j (r a) := by
    have := (q.outer (q.here h)).2.2.1
    rwa [q.index _ h] at this
  have k := (q.disjoint m sz (q.here h) (q.here t) (q.dist h t n)).2.2.1
  exact k (q.index _ t).symm

theorem Taper.two_more (q : Taper M F row face Q w B i j J r wing gap peak) (h : a ∈ J) :
    ∃ b ∈ J, ∃ k ∈ J, a ≠ b ∧ b ≠ k ∧ k ≠ a := by
  obtain ⟨b,t,k,l,r⟩ := one_lt_card.mp (show 1 < (J.erase a).card by
    rw [card_erase_of_mem h,q.three];decide)
  obtain ⟨s,u⟩ := mem_erase.mp t
  obtain ⟨v,f⟩ := mem_erase.mp l
  exact ⟨b,u,k,f,s.symm,r,v⟩

theorem Taper.unique (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : a ∈ J) (o : Private M F (bar B a (j (r a))) P) : P = wing a := by
  obtain ⟨b,u,k,f,n,l,t⟩ := q.two_more h
  rw [← q.row_at h] at o
  exact (q.position _ h).one (q.position _ u) (q.position _ f)
    q.toSpokes m sz (q.dist h u n) (q.dist u f l) (q.dist f h t) o

theorem Taper.release (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : a ∈ J) : Offer M F (row w) (bar B a (j (r a))) (bar B (i w) a) (wing a) := by
  obtain ⟨b,u,k,f,n,l,t⟩ := q.two_more h
  rw [← q.row_at h,← q.join_at h]
  exact (q.position _ h).release (q.position _ u) (q.position _ f)
    q.toSpokes m sz (q.dist h u n) (q.dist u f l) (q.dist f h t) q.root
    (q.different _ h).symm (q.different _ u).symm (q.different _ f).symm

end Sauer.Anchors
