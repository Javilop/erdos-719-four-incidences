import AnclRound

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
abbrev Dispatch.collect (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (demand : Finset α → Fin 3) :=
  ledger L p.tag (p.asks demand)

theorem Dispatch.receipt (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) (n : (common u).Nonempty)
    (f : x ∈ spotted M F row (slots u)) :
    common u ∈ p.collect demand (demand (row x)) := by
  apply mem_ledger.mpr
  refine ⟨u,l,(p.owner_tag n).symm,?_⟩
  unfold asks price
  rw [if_pos n]
  exact mem_purchases.mpr ⟨x,f,rfl⟩

theorem Dispatch.paid_receipt (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .paid) :
    ∃ c, common (origin u) ∈ p.collect demand c := by
  have n := p.pay_origin l
  have v := (mem_reserves.mp (p.of_paid l).1).1
  obtain ⟨x,t⟩ := card_pos.mp (show 0 < (spotted M F row (slots (origin u))).card by
    have := (p.many v n).2.2
    omega)
  exact ⟨_,p.receipt v n t⟩

theorem Dispatch.companion_receipt (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ usePart (thinPart M F L slots row target) job .companion) :
    common (origin u) ∈ p.collect demand (demand (row (x₀ u))) := by
  apply mem_ledger.mpr
  refine ⟨u,in_live l,(p.child_tag l).symm,?_⟩
  unfold asks price
  rw [if_neg (p.source_face l),if_pos l]
  exact mem_singleton_self _

theorem Dispatch.three (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (a : S ∈ p.collect demand c) : S.card = 3 := by
  obtain ⟨u,l,rfl,j⟩ := mem_ledger.mp a
  by_cases n : (common u).Nonempty
  · rw [p.owner_tag n]
    exact ((p.entry _ l).release n).1
  unfold asks price at j
  rw [if_neg n] at j
  split at j
  · rename_i h
    rw [p.child_tag h]
    exact (p.occupy (p.of_companion h).1).triple (p.child_origin h)
  exact (notMem_empty _ j).elim

end Sauer.Anchors
