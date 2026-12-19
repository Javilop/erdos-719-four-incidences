import AnclFunded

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
theorem Dispatch.dormant (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) (n : ¬(common u).Nonempty)
    (t : ¬Thin M F slots row target u) : u ∈ reserves M F L slots row common target := by
  refine mem_reserves.mpr ⟨l,?_,fun h => (n h).elim⟩
  by_cases k : (target u).Nonempty
  · exact .inl k
  have f := not_nonempty_iff_eq_empty.mp k
  have low : ¬(spotted M F row (slots u)).card ≤ 2 := fun z => t ⟨f,z⟩
  have up : (spotted M F row (slots u)).card ≤ 4 :=
    (card_le_card (show spotted M F row (slots u) ⊆ slots u from
      fun _ h => (mem_spotted.mp h).1)).trans (p.entry _ l).size.le
  have off : (spotted M F row (slots u)).card ≠ 4 := fun g => n ((p.entry _ l).four f g)
  right
  omega

theorem Dispatch.keeps (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (a : u ∈ reserves M F L slots row common target)
    (b : u ∉ (usePart (thinPart M F L slots row target) job .companion).image origin) : 1 ≤ p.credits u := by
  unfold credits coin
  rw [if_pos (mem_sdiff.mpr ⟨a,b⟩)]
  omega

theorem Dispatch.quiet (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) (n : ¬(common u).Nonempty)
    (b : u ∉ usePart (thinPart M F L slots row target) job .companion) :
    u ∈ usePart (thinPart M F L slots row target) job .paid ∨ 1 ≤ p.credits u := by
  by_cases t : Thin M F slots row target u
  · have g := mem_thin.mpr ⟨l,t⟩
    cases z : job u with
    | paid => exact .inl (mem_use.mpr ⟨g,z⟩)
    | companion => exact (b (mem_use.mpr ⟨g,z⟩)).elim
    | hall =>
      right
      have j : u ∈ usePart (thinPart M F L slots row target) job .hall := mem_use.mpr ⟨g,z⟩
      unfold credits coin
      rw [if_pos j]
      omega
  right
  apply p.keeps (Dispatch.dormant p l n t)
  intro k
  obtain ⟨v,j,e⟩ := mem_image.mp k
  exact n (e ▸ p.child_origin j)

theorem Dispatch.no_owner (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) (n : ¬(common u).Nonempty) :
    Account L p.tag (p.asks demand) (p.score demand) u := by
  left
  by_cases k : u ∈ usePart (thinPart M F L slots row target) job .companion
  · have v := p.child_cost (demand := demand) k
    unfold asks price
    rw [if_neg n,if_pos k,card_singleton]
    exact v
  have t := p.quiet l n k
  unfold asks price score amount intent
  rw [if_neg n,if_neg k,card_empty,if_neg n]
  change 4 + 0 ≤ _ + p.credits u
  split
  · omega
  rename_i h
  have := t.resolve_left h
  omega

end Sauer.Anchors
