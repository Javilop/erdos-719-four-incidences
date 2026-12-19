import AnclCut
import AnclPriceTotal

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
/-- Color of the single mark at a released row. -/
def blockedBy (row : β → Finset α) (demand : Finset α → Fin 3) (x : β) :=
  some (demand (row x))

def receipts (common : ι → Finset α) (origin : ι → ι) (C₀ : Finset ι) (u : ι) :=
  if u ∈ C₀ then common (origin u) else common u

def price (M F : Family α) (slots : ι → Finset β) (row : β → Finset α)
    (common : ι → Finset α) (x₀ : ι → β) (C₀ : Finset ι)
    (demand : Finset α → Fin 3) (u : ι) : Finset (Fin 3) :=
  if (common u).Nonempty then purchases (spotted M F row (slots u)) (blockedBy row demand)
  else if u ∈ C₀ then {demand (row (x₀ u))} else ∅

def intent (M F : Family α) (slots : ι → Finset β) (row : β → Finset α)
    (common : ι → Finset α) (P₀ : Finset ι)
    (demand : Finset α → Fin 3) (u : ι) : ℕ :=
  if (common u).Nonempty then (payable (spotted M F row (slots u)) (blockedBy row demand)).card
  else if u ∈ P₀ then 4 else 3

/-- Shift the credit of a reserved row to its companion when it
has one. One credit per reservation remains in the total. -/
def coin (K C₀ H₀ : Finset ι) (origin : ι → ι) (u : ι) : ℕ :=
  (if u ∈ K \ C₀.image origin then 1 else 0) +
  (if u ∈ C₀ then 1 else 0) +
  (if u ∈ H₀ then 1 else 0)

def amount (M F : Family α) (slots : ι → Finset β) (row : β → Finset α)
    (common : ι → Finset α) (x₀ : ι → β) (K C₀ H₀ P₀ : Finset ι)
    (origin : ι → ι) (demand : Finset α → Fin 3) (u : ι) : ℕ :=
  intent M F slots row common P₀ demand u + (cuts M F slots row common C₀ x₀ u).card +
  coin K C₀ H₀ origin u

end Sauer.Anchors
