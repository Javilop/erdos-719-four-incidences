import AnclCharge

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
variable {omitAt : ι → Fin 3 → Finset β} {release guardRows : Family α}
theorem Dispatch.protected_row (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (m : MaximalSize F M) (sz : Uniform 4 F) (hk : HallAssignment M F L slots row chosen common target job keep)
    (oo : ∀ u ∈ L, p.Local keep demand u (omitAt u)) (t : W ∈ p.guarded keep) :
    W ∈ M ∧ marks M F W = ∅ ∧ ∃ u ∈ L, ∃ x ∈ slots u, row x = W ∧ ∀ c, x ∉ omitAt u c := by
  rcases mem_union.mp t with i|i
  · obtain ⟨u,j,rfl⟩ := mem_image.mp i
    have d := (mem_reserves.mp j).1
    have e := p.entry _ d
    exact ⟨e.member _ e.choice,(p.occupy j).empty m sz,u,d,_,e.choice,rfl,(oo _ d).reserve j⟩
  obtain ⟨u,j,rfl⟩ := mem_image.mp i
  have d := in_live j
  have e := hk.held _ j
  exact ⟨(p.entry _ d).member _ e.1,e.2.1,u,d,_,e.1,rfl,(oo _ d).hall j⟩

theorem Dispatch.released_row (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (oo : ∀ u ∈ L, p.Local keep demand u (omitAt u)) (t : W ∈ L.biUnion p.releaseRows) :
    Repaid M F W (p.collect demand (demand W)) ∧ ∃ u ∈ L, ∃ x ∈ slots u,
      row x = W ∧ x ∉ omitAt u (demand W) := by
  obtain ⟨u,l,j⟩ := mem_biUnion.mp t
  exact ⟨p.repaid l j,u,l,(oo _ l).shape.safe _ j⟩

theorem Dispatch.local_count (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (m : MaximalSize F M) (sz : Uniform 4 F) (hk : HallAssignment M F L slots row chosen common target job keep)
    (oo : ∀ u ∈ L, p.Local keep demand u (omitAt u)) :
    4 * L.card + (∑ c, (p.collect demand c).card) ≤
      (∑ u ∈ L, ∑ c, (omitAt u c).card) + (L.biUnion p.releaseRows).card +
      (p.guarded keep).card := by
  rw [p.guard_count m sz hk,sum_congr (rfl : L = L) (fun u l => (oo u l).shape.total)]
  exact p.count sz m demand

end Sauer.Anchors
