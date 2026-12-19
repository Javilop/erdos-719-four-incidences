import AnclCollections
import AnclPaidRound
import AnclLateralRound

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
variable {W : Finset α} {O : Fin 3 → Finset β} {R₀ : Family α}
variable {buy : Fin 3 → Family α} {direct : Prop} {count : ℕ} {c c' : Fin 3}
variable {F₀ : Finset α}
structure Dispatch.Local (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (keep : ι → β) (demand : Finset α → Fin 3) (u : ι) (O : Fin 3 → Finset β) : Prop where
  shape : Round M F (slots u) row face demand (p.collect demand) (p.releaseRows u)
    (target u = ∅) (p.want demand u) O
  reserve : u ∈ reserves M F L slots row common target → ∀ c, chosen u ∉ O c
  hall : u ∈ usePart (thinPart M F L slots row target) job .hall → ∀ c, keep u ∉ O c

theorem Dispatch.lateral_round (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (m : MaximalSize F M) (sz : Uniform 4 F)
    (l : u ∈ L) (n : (common u).Nonempty) :
    ∃ O, p.Local keep demand u O := by
  obtain ⟨O,h,s⟩ := Sauer.Anchors.lateral_round (face := face) (demand := demand)
    (buy := p.collect demand) (direct := target u = ∅) (p.many l n).2.2
  refine ⟨O,?_,?_,?_⟩
  · unfold releaseRows cuts want intent
    rw [if_pos n,if_pos n]
    exact h
  · intro j c t
    have d := (mem_spotted.mp (s c t)).2
    rw [(p.occupy j).empty m sz] at d
    exact not_nonempty_empty d
  exact fun j => (p.source_face j n).elim

theorem Dispatch.paid_round (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .paid) : ∃ O, p.Local keep demand u O := by
  obtain ⟨a,b⟩ := mem_use.mp l
  obtain ⟨j,r⟩ := mem_thin.mp a
  obtain ⟨_,i,k,v,q⟩ := p.of_paid l
  obtain ⟨c,w⟩ := p.paid_receipt (demand := demand) l
  obtain ⟨O,h⟩ := Sauer.Anchors.paid_round (M := M) (F := F)
    (row := row) (demand := demand) (face := face) (p.entry _ j).size i k v r.1 w q.2
  have n := p.source_face l
  refine ⟨O,?_,fun t => (p.distinguish j r t rfl).elim,?_⟩
  · have g : u ∉ usePart (thinPart M F L slots row target) job .companion :=
      fun t => Job.noConfusion (b.symm.trans (mem_use.mp t).2)
    unfold releaseRows cuts want intent
    rw [if_neg n,if_neg g,if_neg n,if_pos l]
    exact h
  exact fun t => (Job.noConfusion (b.symm.trans (mem_use.mp t).2))

end Sauer.Anchors
