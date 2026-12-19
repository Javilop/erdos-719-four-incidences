import AnclLiberateFour
import AnclMay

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
open Sauer.Products
variable {S : Finset α}
variable {ι : Type*} {L K T₀ : Finset ι} {slots : ι → Finset β} {links : ι → Family α}
variable {chosen : ι → β} {common target : ι → Finset α} {u v t₀ r₀ : ι}
/-- Shapes supplied by the minimizing contact system after the
matching step. -/
def LiveEntry (M F : Family α) (row face : β → Finset α) (Q : Finset β) (X : Family α) : Prop :=
  (Direct M F row face Q ∧ Present Q face X) ∨
    (∃ w N, ∃ C ∈ X, ∃ D ∈ X, Auxiliary M F row face Q w N C D)

/-- The fields record the chosen position, common face, and
auxiliary recipient. Empty indices are used when inapplicable. -/
structure Entry (M F : Family α) (row face : β → Finset α) (Q : Finset β)
    (X : Family α) (w : β) (S N : Finset α) : Prop extends Positions M F row face Q where
  choice : w ∈ Q
  ordinary : N = ∅ → Direct M F row face Q ∧ Present Q face X
  auxiliary : N.Nonempty → ∃ C ∈ X, ∃ D ∈ X, Auxiliary M F row face Q w N C D
  ordinaryFace : S.Nonempty → N = ∅ ∧ 3 ≤ (spotted M F row Q).card
  release : Releasable M F row Q S X
  reserve : N.Nonempty ∨ (spotted M F row Q).card = 3 → Held M F (row w) S N X
  four : N = ∅ → (spotted M F row Q).card = 4 → S.Nonempty

theorem LiveEntry.select (p : LiveEntry M F row face Q X) (m : MaximalSize F M)
    (sz : Uniform 4 F) : ∃ w S N, Entry M F row face Q X w S N := by
  rcases p with ⟨o,j⟩|⟨w,N,C,r,D,s,q⟩
  · have b : (spotted M F row Q).card ≤ 4 :=
      (card_le_card (show spotted M F row Q ⊆ Q from fun _ t => (mem_spotted.mp t).1)).trans o.size.le
    by_cases h : (spotted M F row Q).card = 3
    · obtain ⟨w,u,S,g,k,_⟩ := o.three m sz j h
      exact ⟨w,S,∅,o.toPositions,u,fun _ => ⟨o,j⟩,fun v => (not_nonempty_empty v).elim,
        fun _ => ⟨rfl,h.ge⟩,k,fun _ => g,fun _ e => by omega⟩
    obtain ⟨w,l⟩ := card_pos.mp (show 0 < Q.card by rw [o.size];decide)
    by_cases k : (spotted M F row Q).card = 4
    · obtain ⟨S,u,f⟩ := o.four m sz j k
      exact ⟨w,S,∅,o.toPositions,l,fun _ => ⟨o,j⟩,fun v => (not_nonempty_empty v).elim,
        fun _ => ⟨rfl,by omega⟩,f,fun v => (v.elim not_nonempty_empty h).elim,fun _ _ => u⟩
    exact ⟨w,∅,∅,o.toPositions,l,fun _ => ⟨o,j⟩,fun v => (not_nonempty_empty v).elim,
      fun v => (not_nonempty_empty v).elim,fun v => (not_nonempty_empty v).elim,
      fun v => (v.elim not_nonempty_empty h).elim,fun _ v => (k v).elim⟩
  have n : N.Nonempty := card_pos.mp (by rw [sz _ (m.1 q.recipient)];decide)
  exact ⟨w,∅,N,q.toPositions,q.here,fun e => (n.ne_empty e).elim,
    fun _ => ⟨C,r,D,s,q⟩,fun v => (not_nonempty_empty v).elim,
    fun v => (not_nonempty_empty v).elim,fun _ => q.held m sz r s,fun e => (n.ne_empty e).elim⟩

end Sauer.Anchors
