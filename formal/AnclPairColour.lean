import AnclDuo
import AnclSkew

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
variable {dropOne : ι → β} {rv : ι → Finset β} {z₁ : Finset α}
theorem Pairing.same (p : Pairing K links R) (j : J ∈ R) (k : J' ∈ R)
    (a : u ∈ J) (b : u ∈ J') : J = J' :=
  Classical.byContradiction fun n => disjoint_left.mp (p.sep _ j _ k n) a b

theorem Pairing.colors (p : Pairing K links R) (rare : Finset ι → Fin 3) :
    ∃ colour : ι → Fin 3, ∀ J ∈ R, ∀ u ∈ J, colour u = rare J := by
  have pick (u) : ∃ c, ∀ J ∈ R, u ∈ J → c = rare J := by
    by_cases h : ∃ J ∈ R, u ∈ J
    · obtain ⟨J,j,k⟩ := h
      exact ⟨rare J,fun _ v f => congrArg rare (p.same j v k f)⟩
    exact ⟨0,fun _ j k => (h ⟨_,j,k⟩).elim⟩
  choose colour b using pick
  exact ⟨colour,fun _ j _ k => b _ _ j k⟩

theorem Pairing.drop_one [Nonempty β] (p : Pairing K links R)
    (h : ∀ u ∈ K, (slots u).card = 4)
    (g : ∀ J ∈ R, (a₀ J).card = 3 ∧ ∀ u ∈ J,
      ChoiceAt slots links allowed u (a₀ J) (duo u)) :
    ∃ dropOne : ι → β, ∀ J ∈ R, ∀ u ∈ J, dropOne u ∈ slots u ∧ dropOne u ∉ duo u := by
  have pick (u) (l : u ∈ R.biUnion id) : ∃ x ∈ slots u, x ∉ duo u := by
    obtain ⟨J,j,k⟩ := mem_biUnion.mp l
    by_contra! i
    have d := card_le_card (show slots u ⊆ duo u from i)
    rw [h _ (p.sub j k),((g _ j).2 _ k).size] at d
    omega
  choose! dropOne i k using pick
  exact ⟨dropOne,fun _ j _ t =>
    ⟨i _ (mem_biUnion.mpr ⟨_,j,t⟩),k _ (mem_biUnion.mpr ⟨_,j,t⟩)⟩⟩

structure Tandem (M : Family α) (K : Finset ι) (slots : ι → Finset β) (links : ι → Family α)
    (row : β → Finset α) (allowed : ι → Finset α → β → β → Prop) (R : Finset (Finset ι))
    (duo : ι → Finset β) (a₀ : Finset ι → Finset α)
    (rare : Finset ι → Fin 3) (colour : ι → Fin 3) (dropOne : ι → β) : Prop
    extends Pairing K links R where
  choice : ∀ J ∈ R, (a₀ J).card = 3 ∧ ∀ u ∈ J,
      ChoiceAt slots links allowed u (a₀ J) (duo u)
  varied : SkewSplit M R row (fun J => J.biUnion duo) rare
  same_color : ∀ J ∈ R, ∀ u ∈ J, colour u = rare J
  other : ∀ J ∈ R, ∀ u ∈ J, dropOne u ∈ slots u ∧ dropOne u ∉ duo u

theorem Pairing.prepare [Nonempty β] (p : Pairing K links R) (a : Authorized K slots links allowed)
    (s : ∀ u ∈ K, Positions M F row face (slots u)) :
    ∃ duo a₀ rare colour dropOne, Tandem M K slots links row allowed R duo a₀ rare colour dropOne := by
  obtain ⟨a₀,duo,g⟩ := p.choices a
  obtain ⟨dropOne,b⟩ := p.drop_one (fun _ k => (s _ k).size) g
  have d : ∀ J ∈ R, ∀ u ∈ J, Set.InjOn row (duo u) :=
    fun _ j _ k => (s _ (p.sub j k)).distinct.mono (Finset.coe_subset.mpr ((g _ j).2 _ k).inside)
  obtain ⟨rare,k⟩ := p.balance (fun _ j _ k => ((g _ j).2 _ k).size) d M
  obtain ⟨colour,f⟩ := p.colors rare
  exact ⟨_,_,_,_,_,p,g,k,f,b⟩

end Sauer.Anchors
