import AnclTable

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
/-- Distinct live complete components cannot use the same
four-record row for an auxiliary edge. -/
def OnePattern (M F : Family α) (L : Finset ι) (slots : ι → Finset β)
    (row face : β → Finset α) (links : ι → Family α) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ N,
    (∃ x, ∃ C ∈ links u, ∃ D ∈ links u, Auxiliary M F row face (slots u) x N C D) →
    (∃ y, ∃ C ∈ links v, ∃ D ∈ links v, Auxiliary M F row face (slots v) y N C D) → False

structure Board (M F : Family α) (L : Finset ι) (slots : ι → Finset β)
    (row face : β → Finset α) (links : ι → Family α) (chosen : ι → β)
    (common target : ι → Finset α) : Prop where
  entry : ∀ u ∈ L, Entry M F row face (slots u) (links u) (chosen u) (common u) (target u)
  live : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → Apart (links u) (links v)
  distinct : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → (target u).Nonempty → target v ≠ target u

theorem board_of_entries [Nonempty β] (m : MaximalSize F M) (sz : Uniform 4 F)
    (s : ∀ u ∈ L, LiveEntry M F row face (slots u) (links u))
    (l : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → Apart (links u) (links v))
    (k : OnePattern M F L slots row face links) :
    ∃ chosen common target, Board M F L slots row face links chosen common target := by
  classical
  choose! p a b h using (fun u t => (s u t).select m sz)
  refine ⟨p,a,b,h,l,?_⟩
  intro u r v t n g e
  have x := (h u r).auxiliary g
  have y := (h v t).auxiliary (e.symm ▸ g)
  rw [e] at y
  exact k u r v t n (b u) ⟨_,x⟩ ⟨_,y⟩

/-- Those entries with an actual reservation. -/
def reserves (M F : Family α) (L : Finset ι) (slots : ι → Finset β)
    (row : β → Finset α) (common target : ι → Finset α) : Finset ι := by
  classical
  exact L.filter fun u =>
    ((target u).Nonempty ∨ (spotted M F row (slots u)).card = 3) ∧
      ((common u).Nonempty → ∀ v ∈ L, u ≠ v → common v ≠ common u)

theorem mem_reserves :
    u ∈ reserves M F L slots row common target ↔ u ∈ L ∧
      ((target u).Nonempty ∨ (spotted M F row (slots u)).card = 3) ∧
      ((common u).Nonempty → ∀ v ∈ L, u ≠ v → common v ≠ common u) := by
  classical
  exact mem_filter

end Sauer.Anchors
