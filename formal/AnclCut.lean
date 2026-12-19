import AnclDisjoint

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
theorem Dispatch.source_face (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job kind) : ¬(common u).Nonempty := by
  intro h
  have n := (p.many (in_live l) h).2.2
  have t := (mem_thin.mp (mem_use.mp l).1).2.2
  omega

theorem Dispatch.cut_disjoint (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (m : MaximalSize F M) (sz : Uniform 4 F) :
    Set.PairwiseDisjoint (↑L : Set ι) (cuts M F slots row common (usePart (thinPart M F L slots row target) job .companion) x₀) := by
  classical
  intro u l v r t
  unfold Function.onFun cuts
  split
  · rename_i h
    split
    · exact p.separate m sz l r t h (by assumption)
    split
    · rename_i j
      refine disjoint_left.mpr ?_
      intro W f g
      obtain ⟨x,a,rfl⟩ := mem_image.mp f
      exact p.not_companion m sz l h a j (mem_singleton.mp g)
    exact disjoint_empty_right _
  split
  · rename_i j
    split
    · rename_i h
      refine disjoint_left.mpr ?_
      intro W f g
      obtain ⟨x,a,rfl⟩ := mem_image.mp g
      exact p.not_companion m sz r h a j (mem_singleton.mp f)
    split
    · rename_i k
      exact disjoint_singleton.mpr (fun f => t
        (p.companion_distinct m sz j k f))
    exact disjoint_empty_right _
  exact disjoint_empty_left _

open scoped Classical in
theorem Dispatch.cut_count (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ L) :
    (cuts M F slots row common (usePart (thinPart M F L slots row target) job .companion) x₀ u).card =
      (if (common u).Nonempty then (spotted M F row (slots u)).card
       else if u ∈ usePart (thinPart M F L slots row target) job .companion then 1 else 0) := by
  classical
  unfold cuts
  split
  · exact card_image_of_injOn (fun _ i _ j => (p.entry _ l).distinct
      (mem_spotted.mp i).1 (mem_spotted.mp j).1)
  split <;> simp

end Sauer.Anchors
