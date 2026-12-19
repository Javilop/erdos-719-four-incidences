import AnclControlRows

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
/-- An empty row which no earlier reservation uses. -/
def Vacant (M F : Family α) (row : β → Finset α) (slots : ι → Finset β)
    (chosen : ι → β) (K : Finset ι) (u : ι) (x : β) : Prop :=
  x ∈ slots u ∧ marks M F (row x) = ∅ ∧ ∀ v ∈ K, row x ≠ row (chosen v)

/-- Buy the face of the source v and use it to omit the two
endpoints of this connector in the same color. -/
def Deal (slots : ι → Finset β) (face : β → Finset α)
    (common : ι → Finset α) (u v : ι) (x y : β) : Prop :=
  x ∈ slots u ∧ y ∈ slots u ∧ x ≠ y ∧ exposes (common v) (face x ∪ face y)

/-- Keep x, omit y in all three colors, and release the unique
mark of row x, paid from the source v. -/
def Side (M F : Family α) (slots : ι → Finset β) (row : β → Finset α) (links : ι → Family α)
    (chosen : ι → β) (common : ι → Finset α) (u v : ι) (x y : β) : Prop :=
  x ∈ spotted M F row (slots u) ∧ y ∈ spotted M F row (slots u) ∧ x ≠ y ∧
    MayRelease M F (row x) (row (chosen v)) (common v) (links v) (links u)

def Route (M F : Family α) (slots : ι → Finset β) (row face : β → Finset α)
    (links : ι → Family α) (chosen : ι → β) (common : ι → Finset α) (K : Finset ι)
    (u : ι) : Prop :=
  (∃ x y, Vacant M F row slots chosen K u x ∧ Vacant M F row slots chosen K u y ∧ x ≠ y) ∨
    (∃ v ∈ K, ∃ x y, Deal slots face common u v x y) ∨
    (∃ v ∈ K, ∃ x y, Side M F slots row links chosen common u v x y)

theorem clean_or_held (h : x ∈ slots u) (n : marks M F (row x) = ∅) :
    Vacant M F row slots chosen K u x ∨
    ∃ v ∈ K, row x = row (chosen v) := by
  by_cases k : ∃ v ∈ K, row x = row (chosen v)
  · exact .inr k
  exact .inl ⟨h,n,fun v j g => k ⟨v,j,g⟩⟩

theorem clean_of (h : x ∈ Q) (t : x ∉ spotted M F row Q) :
    marks M F (row x) = ∅ := by
  by_contra v
  exact t (mem_spotted.mpr ⟨h,nonempty_iff_ne_empty.mpr v⟩)

end Sauer.Anchors
