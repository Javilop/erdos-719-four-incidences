import AnclRoutesEnd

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
inductive Job
| hall
| paid
| companion
deriving DecidableEq, Inhabited

def Duty (M F : Family α) (slots : ι → Finset β) (row face : β → Finset α)
    (links : ι → Family α) (chosen : ι → β) (common : ι → Finset α) (K : Finset ι)
    (u : ι) (job : Job) (v : ι) (x y : β) : Prop :=
  match job with
  | .hall => Vacant M F row slots chosen K u x ∧ Vacant M F row slots chosen K u y ∧ x ≠ y
  | .paid => v ∈ K ∧ Deal slots face common u v x y
  | .companion => v ∈ K ∧ Side M F slots row links chosen common u v x y

theorem Route.choose (p : Route M F slots row face links chosen common K u) :
    ∃ job v x y, Duty M F slots row face links chosen common K u job v x y := by
  rcases p with ⟨x,y,k⟩|⟨v,l,x,y,h⟩|⟨v,l,x,y,h⟩
  · exact ⟨.hall,u,x,y,k⟩
  · exact ⟨.paid,v,x,y,l,h⟩
  exact ⟨.companion,v,x,y,l,h⟩

def thinPart (M F : Family α) (L : Finset ι) (slots : ι → Finset β)
    (row : β → Finset α) (target : ι → Finset α) : Finset ι := by
  classical
  exact L.filter (Thin M F slots row target)

theorem mem_thin :
    u ∈ thinPart M F L slots row target ↔ u ∈ L ∧ Thin M F slots row target u := by
  classical
  exact mem_filter

def usePart (L : Finset ι) (job : ι → Job) (kind : Job) := L.filter fun u => job u = kind

theorem mem_use {job : ι → Job} {kind : Job} :
    u ∈ usePart L job kind ↔ u ∈ L ∧ job u = kind := mem_filter

end Sauer.Anchors
