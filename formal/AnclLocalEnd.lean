import AnclLocal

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
theorem Dispatch.companion_round (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .companion) : ∃ O, p.Local keep demand u O := by
  obtain ⟨a,b⟩ := mem_use.mp l
  obtain ⟨j,r⟩ := mem_thin.mp a
  obtain ⟨_,i,k,v,_⟩ := p.of_companion l
  have n := p.source_face l
  have h : u ∉ usePart (thinPart M F L slots row target) job .paid :=
    fun t => Job.noConfusion (b.symm.trans (mem_use.mp t).2)
  refine ⟨fun _ => {y₀ u},?_,fun t => (p.distinguish j r t rfl).elim,?_⟩
  · unfold releaseRows cuts want intent
    rw [if_neg n,if_pos l,if_neg n,if_neg h]
    exact repeat_round (mem_spotted.mp i).1 (mem_spotted.mp k).1 v (mem_spotted.mp k).2
  exact fun t => Job.noConfusion (b.symm.trans (mem_use.mp t).2)

theorem Dispatch.single_side (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (hk : HallAssignment M F L slots row chosen common target job keep)
    (l : u ∈ L) (n : ¬(common u).Nonempty)
    (q : u ∉ usePart (thinPart M F L slots row target) job .paid) (t : u ∉ usePart (thinPart M F L slots row target) job .companion) :
    ∃ O, p.Local keep demand u O := by
  have aux : ∃ w ∈ slots u, (u ∈ reserves M F L slots row common target → chosen u = w) ∧
      (u ∈ usePart (thinPart M F L slots row target) job .hall → keep u = w) := by
    by_cases b : Thin M F slots row target u
    · have h : u ∈ usePart (thinPart M F L slots row target) job .hall := by
        have g := mem_thin.mpr ⟨l,b⟩
        cases z : job u with
        | paid => exact (q (mem_use.mpr ⟨g,z⟩)).elim
        | companion => exact (t (mem_use.mpr ⟨g,z⟩)).elim
        | hall => exact mem_use.mpr ⟨g,z⟩
      exact ⟨_,(hk.held _ h).1,fun k => (p.distinguish l b k rfl).elim,fun _ => rfl⟩
    exact ⟨_,(p.entry _ l).choice,fun _ => rfl,fun j => (b (mem_thin.mp (mem_use.mp j).1).2).elim⟩
  obtain ⟨w,i,j,g⟩ := aux
  obtain ⟨O,e,v⟩ := single_round (M := M) (F := F) (row := row) (face := face)
    (demand := demand) (buy := p.collect demand) (direct := target u = ∅) (p.entry _ l).size i
  refine ⟨O,?_,fun h => j h ▸ v,fun h => g h ▸ v⟩
  unfold releaseRows cuts want intent
  rw [if_neg n,if_neg t,if_neg n,if_neg q]
  exact e

theorem Dispatch.local_all (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (m : MaximalSize F M) (sz : Uniform 4 F)
    (hk : HallAssignment M F L slots row chosen common target job keep) (l : u ∈ L) : ∃ O, p.Local keep demand u O := by
  by_cases n : (common u).Nonempty
  · exact p.lateral_round m sz l n
  by_cases q : u ∈ usePart (thinPart M F L slots row target) job .paid
  · exact p.paid_round q
  by_cases t : u ∈ usePart (thinPart M F L slots row target) job .companion
  · exact p.companion_round t
  exact p.single_side hk l n q t

end Sauer.Anchors
