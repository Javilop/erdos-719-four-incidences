import AnclQuiet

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
/-- A three-marked source without the extra credit has either a
companion or another component in its common-face group. -/
theorem Dispatch.partner (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) (n : (common u).Nonempty)
    (h : (spotted M F row (slots u)).card = 3) (z : p.credits u = 0) :
    ∃ v ∈ L, u ≠ v ∧ p.tag v = p.tag u ∧ 5 ≤ p.score demand v := by
  rw [p.owner_tag n]
  by_cases k : u ∈ (usePart (thinPart M F L slots row target) job .companion).image origin
  · obtain ⟨v,j,e⟩ := mem_image.mp k
    exact ⟨v,in_live j,fun g => p.not_child n (g.symm ▸ j),
      (p.child_tag j).trans (congrArg common e),p.child_cost j⟩
  have g : ¬∀ v ∈ L, u ≠ v → common v ≠ common u := by
    intro i
    have r := p.keeps (mem_reserves.mpr ⟨l,.inr h,fun _ => i⟩) k
    omega
  push Not at g
  obtain ⟨v,j,e,t⟩ := g
  have b : (common v).Nonempty := t.symm ▸ n
  exact ⟨v,j,e,(p.owner_tag b).trans t,p.owner_min j b⟩

theorem Dispatch.accounts (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (l : u ∈ L) :
    Account L p.tag (p.asks demand) (p.score demand) u := by
  by_cases n : (common u).Nonempty
  · have j := (p.many l n).2.2
    have q := card_pos.mp (show 0 < (spotted M F row (slots u)).card by omega)
    have k := payable_size q (blockedBy row demand)
    have d := paid_or_all (spotted M F row (slots u)) (blockedBy row demand)
    have b := ceiling3 (purchases (spotted M F row (slots u)) (blockedBy row demand))
    have v := p.owner_cost (demand := demand) l n
    have cost : p.asks demand u = purchases (spotted M F row (slots u)) (blockedBy row demand) :=
      if_pos n
    by_cases c : 4 + (p.asks demand u).card ≤ p.score demand u
    · exact .inl c
    rw [cost] at c
    exact .inr ⟨by omega,p.partner l n (by omega) (by omega)⟩
  exact p.no_owner l n

theorem Dispatch.count (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (sz : Uniform 4 F) (m : MaximalSize F M)
    (demand : Finset α → Fin 3) :
    4 * L.card + (∑ c, (ledger L p.tag (p.asks demand) c).card) ≤
      (∑ u ∈ L, p.want demand u) + (L.biUnion p.releaseRows).card +
      ((reserves M F L slots row common target).card + (usePart (thinPart M F L slots row target) job .hall).card) := by
  rw [card_biUnion (p.cut_disjoint m sz),← p.tally sz,← sum_add_distrib,← sum_add_distrib]
  exact ledger_total (key := p.tag) (colors := p.asks demand) (score := p.score demand)
    (fun _ l => p.accounts l)

end Sauer.Anchors
