import AnclDispatch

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
structure HallAssignment (M F : Family α) (L : Finset ι) (slots : ι → Finset β)
    (row : β → Finset α) (chosen : ι → β) (common target : ι → Finset α)
    (job : ι → Job) (keep : ι → β) : Prop where
  held : ∀ u ∈ usePart (thinPart M F L slots row target) job .hall, Vacant M F row slots chosen (reserves M F L slots row common target) u (keep u)
  distinct : Set.InjOn (fun u => row (keep u)) (usePart (thinPart M F L slots row target) job .hall)

theorem Dispatch.connection (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job kind)
    (a : x ∈ slots u) (b : y ∈ slots u) (n : x ≠ y) :
    face x ∪ face y ∈ links u ∧ Connector M F (row x) (row y) (face x ∪ face y) := by
  obtain ⟨i,g⟩ := mem_thin.mp (mem_use.mp l).1
  obtain ⟨q,j⟩ := p.thin i g
  exact ⟨j _ a _ b n,q.link _ a _ b n⟩

theorem Dispatch.hall_connector (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .hall) :
    face (x₀ u) ∪ face (y₀ u) ∈ links u ∧
      Connector M F (row (x₀ u)) (row (y₀ u)) (face (x₀ u) ∪ face (y₀ u)) := by
  obtain ⟨i,j,n⟩ := p.of_hall l
  exact p.connection l i.1 j.1 n

theorem Dispatch.hall (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (m : MaximalSize F M) : ∃ keep, HallAssignment M F L slots row chosen common target job keep := by
  classical
  let V := usePart (thinPart M F L slots row target) job .hall
  let pairs := fun u => ({row (x₀ u),row (y₀ u)} : Family α)
  let c := fun u => face (x₀ u) ∪ face (y₀ u)
  have f (u) (l : u ∈ V) := (mem_thin.mp (mem_use.mp l).1).1
  obtain ⟨r,h,k⟩ := assign m V pairs c
    (fun _ l => (p.hall_connector l).2.member) (fun _ l => (p.hall_connector l).2.exactRows.le)
    (fun _ l _ t n => p.live _ (f _ l) _ (f _ t) n
      _ (p.hall_connector l).1 _ (p.hall_connector t).1)
  let keep := fun u => if row (x₀ u) = r u then x₀ u else y₀ u
  have pick (u) (l : u ∈ V) :
      Vacant M F row slots chosen (reserves M F L slots row common target) u (keep u) ∧ row (keep u) = r u := by
    obtain ⟨a,b,_⟩ := p.of_hall l
    unfold keep
    split
    · exact ⟨a,by assumption⟩
    rename_i n
    exact ⟨b,(mem_singleton.mp ((mem_insert.mp (k _ l)).resolve_left (Ne.symm n))).symm⟩
  refine ⟨keep,fun _ l => (pick _ l).1,?_⟩
  intro u l v t e
  exact h l t (((pick _ l).2.symm.trans e).trans (pick _ t).2)

end Sauer.Anchors
