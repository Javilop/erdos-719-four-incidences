import AnclFinance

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
variable {S₁ : Finset α}
variable {x₀ y₀ : ι → β} {origin : ι → ι}
variable {job : ι → Job} {keep : ι → β}
variable {kind : Job} {r' : ι → Finset α}
variable {U' : Finset α}
open scoped Classical
variable {demand : Finset α → Fin 3} {C₀ P₀ H₀ : Finset ι}
theorem Dispatch.not_child (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (n : (common u).Nonempty) :
    u ∉ usePart (thinPart M F L slots row target) job .companion := fun l => p.source_face l n

theorem Dispatch.owner_tag (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (n : (common u).Nonempty) :
    p.tag u = common u := if_neg (p.not_child n)

theorem Dispatch.child_tag (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ usePart (thinPart M F L slots row target) job .companion) :
    p.tag u = common (origin u) := if_pos l

theorem Dispatch.owner_cost (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) (n : (common u).Nonempty) :
    p.score demand u = (payable (spotted M F row (slots u)) (blockedBy row demand)).card +
      (spotted M F row (slots u)).card + p.credits u := by
  unfold score amount intent
  rw [p.cut_count l,if_pos n,if_pos n]

theorem Dispatch.child_cost (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (k : u ∈ usePart (thinPart M F L slots row target) job .companion) :
    5 ≤ p.score demand u := by
  have n := p.source_face k
  unfold score amount intent
  rw [p.cut_count (in_live k),if_neg n,if_neg n,if_pos k]
  unfold coin
  rw [if_pos k]
  split <;> omega

theorem Dispatch.owner_min (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) (n : (common u).Nonempty) :
    5 ≤ p.score demand u := by
  have z := (p.many l n).2.2
  have h := payable_size (card_pos.mp (show 0 < (spotted M F row (slots u)).card by omega))
    (blockedBy row demand)
  rw [p.owner_cost l n]
  omega

theorem Dispatch.child_origin (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ usePart (thinPart M F L slots row target) job .companion) :
    (common (origin u)).Nonempty := (p.of_companion l).2.2.2.2.payload.1

theorem Dispatch.pay_origin (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ usePart (thinPart M F L slots row target) job .paid) :
    (common (origin u)).Nonempty := (p.of_paid l).2.2.2.2.1

end Sauer.Anchors
