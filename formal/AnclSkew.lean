import AnclBalance
import AnclPair
import AnclLive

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
variable {R : Finset (Finset ι)} {J J' : Finset ι}
variable {duo : ι → Finset β} {allowed : ι → Finset α → β → β → Prop}
variable {ends : Finset ι → Finset β} {rare : Finset ι → Fin 3} {a₀ : Finset ι → Finset α}
variable {colour : ι → Fin 3} {fixed : ι → Finset α} {Y : Finset β}
/-- The different remaining colors needed for a row with four
positions chosen for repeated omission. -/
def SkewSplit (M : Family α) (R : Finset (Finset ι)) (row : β → Finset α)
    (ends : Finset ι → Finset β) (rare : Finset ι → Fin 3) : Prop :=
  ∀ W ∈ M, 4 ≤ ((R.biUnion ends).filter fun x => row x = W).card →
    ∃ J ∈ R, ∃ J' ∈ R, rare J ≠ rare J' ∧
      (∃ x ∈ ends J, row x = W) ∧ (∃ y ∈ ends J', row y = W)

theorem split_colours (M : Family α)
    (sz : ∀ J ∈ R, (ends J).card ≤ 4)
    (low : ∀ J ∈ R, ∀ W, ((ends J).filter fun x => row x = W).card ≤ 2) :
    ∃ rare, SkewSplit M R row ends rare := by
  let weight (W) (J) := ((ends J).filter fun x => row x = W).card
  let Z := M.filter fun W => 4 ≤ ((R.biUnion ends).filter fun x => row x = W).card
  have a : ∀ W ∈ Z, 4 ≤ ∑ J ∈ R, weight W J := by
    intro W t
    have d := (mem_filter.mp t).2
    rw [filter_biUnion] at d
    exact d.trans card_biUnion_le
  have b : ∀ J ∈ R, (∑ W ∈ Z, weight W J) ≤ 4 := by
    intro J j
    unfold weight
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans (sz _ j)
  obtain ⟨rare,k⟩ := balance Z R weight (d := 4) (by decide) a b
    (fun W _ J j => (low _ j _).trans_lt (by decide))
  refine ⟨rare,?_⟩
  intro W w g
  obtain ⟨J,t,J',d,r,v,n⟩ := k _ (mem_filter.mpr ⟨w,g⟩)
  obtain ⟨x,i⟩ := card_pos.mp r
  obtain ⟨y,h⟩ := card_pos.mp v
  exact ⟨J,t,J',d,n,⟨x,mem_filter.mp i⟩,⟨y,mem_filter.mp h⟩⟩

theorem Pairing.two (p : Pairing K links R) (j : J ∈ R) : J.card = 2 := by
  obtain ⟨_,_,_,_,n,rfl,_⟩ := p.valid _ j
  simp [n]

theorem Pairing.sub (p : Pairing K links R) (j : J ∈ R) : J ⊆ K := by
  obtain ⟨_,a,_,b,_,rfl,_⟩ := p.valid _ j
  exact insert_subset a (singleton_subset_iff.mpr b)

theorem Pairing.balance (p : Pairing K links R)
    (l : ∀ J ∈ R, ∀ u ∈ J, (duo u).card = 2)
    (k : ∀ J ∈ R, ∀ u ∈ J, Set.InjOn row (duo u)) (M : Family α) :
    ∃ rare, SkewSplit M R row (fun J => J.biUnion duo) rare := by
  apply split_colours
  · intro J j
    refine card_biUnion_le.trans ?_
    have t := sum_congr (rfl : J = J) (l _ j)
    rw [t]
    simp [p.two j]
  · intro J j W
    rw [filter_biUnion]
    refine card_biUnion_le.trans ?_
    have t (u) (i : u ∈ J) : ((duo u).filter fun x => row x = W).card ≤ 1 := by
      apply card_le_one.mpr
      intro x a y b
      obtain ⟨a,r⟩ := mem_filter.mp a
      obtain ⟨b,s⟩ := mem_filter.mp b
      exact k _ j _ i a b (r.trans s.symm)
    exact (sum_le_sum t).trans (by simp [p.two j])

end Sauer.Anchors
