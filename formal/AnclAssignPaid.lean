import AnclAssignLive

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
theorem in_live (l : u ∈ usePart (thinPart M F L slots row target) job kind) : u ∈ L :=
  (mem_thin.mp (mem_use.mp l).1).1

theorem Dispatch.paid_connector (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .paid) :
    face (x₀ u) ∪ face (y₀ u) ∈ links u ∧
      Connector M F (row (x₀ u)) (row (y₀ u)) (face (x₀ u) ∪ face (y₀ u)) := by
  obtain ⟨_,i,j,n,_⟩ := p.of_paid l
  exact p.connection l i j n

theorem Dispatch.one_charge (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (sz : Uniform 4 F) :
    Set.InjOn origin (usePart (thinPart M F L slots row target) job .paid) := by
  intro u l v r t
  by_contra n
  obtain ⟨k,_,_,_,a⟩ := p.of_paid l
  obtain ⟨_,_,_,_,b⟩ := p.of_paid r
  rw [← t] at b
  obtain ⟨h,i⟩ := p.paid_connector l
  obtain ⟨g,j⟩ := p.paid_connector r
  exact p.live _ (in_live l) _ (in_live r) n _ h _ g
    (exposes.unique sz ((p.occupy k).triple a.1) a b i.member j.member)

theorem Dispatch.source_away (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (v₀ : v ∈ reserves M F L slots row common target)
    (l : u ∈ usePart (thinPart M F L slots row target) job kind) :
    Apart (links v) (links u) := by
  obtain ⟨a,b⟩ := mem_thin.mp (mem_use.mp l).1
  exact p.live _ (mem_reserves.mp v₀).1 _ a (p.distinguish a b v₀).symm

theorem Dispatch.one_companion (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (sz : Uniform 4 F) :
    Set.InjOn origin (usePart (thinPart M F L slots row target) job .companion) := by
  intro u l v r t
  by_contra n
  obtain ⟨k,_,_,_,a⟩ := p.of_companion l
  obtain ⟨_,_,_,_,b⟩ := p.of_companion r
  rw [← t] at b
  exact a.unique b sz (p.live _ (in_live l) _ (in_live r) n) (p.source_away k r)

theorem Dispatch.companion_distinct (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (m : MaximalSize F M) (sz : Uniform 4 F) :
    Set.InjOn (fun u => row (x₀ u)) (usePart (thinPart M F L slots row target) job .companion) := by
  intro u l v r t
  change row (x₀ u) = row (x₀ v) at t
  by_contra n
  obtain ⟨k,_,_,_,a⟩ := p.of_companion l
  obtain ⟨_,_,_,_,b⟩ := p.of_companion r
  rw [← t] at b
  exact a.no_shared b m sz (p.live _ (in_live l) _ (in_live r) n) (p.source_away k r)

end Sauer.Anchors
