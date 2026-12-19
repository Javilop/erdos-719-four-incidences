import AnclSpotted
import AnclOffered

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
theorem Wing.from_other (p : Wing M F row Q x P d s) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (n : w ≠ x) (t : s ≠ i w) :
    Offer M F (row w) (row x) (face w ∪ face x) P := by
  refine ⟨q.link _ u _ p.here n,p.privateAt,?_⟩
  rw [union_comm]
  exact fun g => p.external q m sz u n.symm t g.symm

theorem Wing.expose (p : Wing M F row Q x P d s) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (n : w ≠ x)
    (h : Held M F (row w) S N X) (k : ∀ A ∈ X, ¬Touch A (face w ∪ face x))
    (no : ¬exposes S (face w ∪ face x)) (t : s ≠ i w) : exposes S P :=
  (h.force m sz (p.from_other q m sz u n t) (fun g => n (q.distinct u p.here g))
    (q.short _ p.here) k).resolve_left no

/-- An interior choice points into the reserved row. An inactive
one already does so by definition. For an active one use the fact
that its private member must contain two points of that row. -/
theorem Wing.turns (p : Wing M F row Q x P d s) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (n : w ≠ x)
    (h : Held M F (row w) S N X) (k : ∀ A ∈ X, ¬Touch A (face w ∪ face x))
    (no : ¬exposes S (face w ∪ face x)) (g : d ≠ i x) : s ∈ row w := by
  by_contra v
  have t : s ≠ i w := fun f => v (f.symm ▸ (q.outer u).1)
  have f := h.contact (p.expose q m sz u n h k no t)
  have b := p.interior q g
  have z : row w ∩ P ⊆ B.erase d := by
    intro a l
    obtain ⟨r,j₀⟩ := mem_inter.mp l
    obtain ⟨g₀,g₁⟩ := (p.owner.mem.mp j₀).resolve_left (fun f => v (f ▸ r))
    exact mem_erase.mpr ⟨g₀,(q.separated m sz u p.here n) ▸
      (mem_inter.mpr ⟨r,g₁⟩ : a ∈ row w ∩ row x)⟩
  have a := f.trans (card_le_card z)
  rw [card_erase_of_mem b,q.two] at a
  omega

end Sauer.Anchors
