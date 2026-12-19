import AnclDuty
import AnclAssign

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
structure Dispatch (M F : Family α) (L : Finset ι) (slots : ι → Finset β)
    (row face : β → Finset α) (links : ι → Family α) (chosen : ι → β)
    (common target : ι → Finset α) (job : ι → Job) (origin : ι → ι) (x₀ y₀ : ι → β) : Prop
    extends Board M F L slots row face links chosen common target where
  duty : ∀ u ∈ thinPart M F L slots row target, Duty M F slots row face links chosen common (reserves M F L slots row common target) u (job u) (origin u) (x₀ u) (y₀ u)

theorem Board.dispatch [Nonempty β] (p : Board M F L slots row face links chosen common target)
    (m : MaximalSize F M) (sz : Uniform 4 F) :
    ∃ job origin x₀ y₀, Dispatch M F L slots row face links chosen common target job origin x₀ y₀ := by
  classical
  by_cases k : Nonempty ι
  · have f (u) (l : u ∈ thinPart M F L slots row target) :=
      (p.route m sz (mem_thin.mp l).1 (mem_thin.mp l).2).choose
    choose! job origin x₀ y₀ r using f
    exact ⟨_,_,_,_,p,r⟩
  let i : IsEmpty ι := not_nonempty_iff.mp k
  exact ⟨fun _ => .hall,id,fun _ => Classical.arbitrary _,fun _ => Classical.arbitrary _,
    p,fun u => isEmptyElim u⟩

theorem Dispatch.of_hall (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .hall) :
    Vacant M F row slots chosen (reserves M F L slots row common target) u (x₀ u) ∧ Vacant M F row slots chosen (reserves M F L slots row common target) u (y₀ u) ∧ x₀ u ≠ y₀ u := by
  obtain ⟨a,b⟩ := mem_use.mp l
  have t := p.duty _ a
  rw [b] at t
  exact t

theorem Dispatch.of_paid (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .paid) :
    origin u ∈ reserves M F L slots row common target ∧ Deal slots face common u (origin u) (x₀ u) (y₀ u) := by
  obtain ⟨a,b⟩ := mem_use.mp l
  have t := p.duty _ a
  rw [b] at t
  exact t

theorem Dispatch.of_companion (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .companion) :
    origin u ∈ reserves M F L slots row common target ∧ Side M F slots row links chosen common u (origin u) (x₀ u) (y₀ u) := by
  obtain ⟨a,b⟩ := mem_use.mp l
  have t := p.duty _ a
  rw [b] at t
  exact t

end Sauer.Anchors
