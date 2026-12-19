import AnclHeld

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}
variable {step pigment : α → α}
open Sauer.Products

variable {B' I' : Finset α} {e' d' x' : α} {tail' step' pigment' : α → α}
variable {wing' : α → Finset α}
variable {S S' : Finset α}
variable {h h' u' : α}
variable {X X' : Family α}
variable {J : Finset α} {v' s' : α}
/-- With one reserved row any offer of another live component is
paid through the lateral face, unless the private member contains
that same face. -/
theorem Held.force (p : Held M F U S N X) (m : MaximalSize F M) (sz : Uniform 4 F)
    (q : Offer M F U W Z H) (n : U ≠ W) (w : (marks M F W).card ≤ 1)
    (k : ∀ A ∈ X, ¬Touch A Z) : exposes S Z ∨ exposes S H := by
  rcases p with ⟨_,_,_,_,_,_,_,g⟩|⟨_,C,u,D,l,_,_,_,_,g⟩
  · exact g.force m sz q n (fun _ v => k _ (g.fromRoot _ v))
  exact (g.incompatible m sz q (g.long m sz w) n (k _ u) (k _ l)).elim

theorem Held.pair (p : Held M F U S N X) (k : S.Nonempty) :
    (U ∩ S).card = 2 := by
  rcases p with ⟨_,B,_,_,_,_,_,g⟩|⟨rfl,_⟩
  · obtain ⟨a,t,rfl⟩ := g.lateral k
    have eq : U ∩ insert a B = B := by
      apply Subset.antisymm
      · intro x l
        obtain ⟨u,v⟩ := mem_inter.mp l
        exact (mem_insert.mp v).resolve_left (fun f => t.out (f ▸ u))
      exact subset_inter t.core (subset_insert _ _)
    rw [eq,t.two]
  exact (not_nonempty_empty k).elim

theorem Held.contact (p : Held M F U S N X) (t : exposes S P) :
    2 ≤ (U ∩ P).card := by
  rw [← p.pair t.1]
  exact card_le_card (inter_subset_inter (Subset.refl _) t.2)

end Sauer.Anchors
