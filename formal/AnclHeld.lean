import AnclPaymentEdge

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
theorem apart_flip (z : Apart X X') : Apart X' X := fun _ h _ k t => z _ k _ h t.symm

theorem Anchor.target (p : Anchor M F U N C D d t u v) (m : MaximalSize F M) (sz : Uniform 4 F) : N.Nonempty :=
  ⟨_,(p.enter m sz).1⟩

/-- Distinct reservations on a live component family. Equal
nonempty common faces have already been grouped together.
A four-mark recipient belongs to just one auxiliary pattern. -/
theorem Held.distinct (p : Held M F U S N X) (q : Held M F W S' R X')
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart X X')
    (l : S.Nonempty → S' ≠ S) (k : N.Nonempty → R ≠ N) : U ≠ W := by
  rcases p with ⟨_,_,_,_,_,_,_,h⟩|⟨_,C,r,D,s,_,_,_,_,h⟩ <;>
    rcases q with ⟨_,_,_,_,_,_,_,g⟩|⟨_,J,c,K,d,_,_,_,_,g⟩
  · rintro rfl
    have x := h.coincide g.toScene m sz
      (fun _ u _ v => z _ (h.fromRoot _ u) _ (g.fromRoot _ v))
    exact l x.1 x.2
  · exact (g.diff_ordinary h m sz c d (apart_flip z)).symm
  · exact h.diff_ordinary g m sz r s z
  exact h.diff_anchor g m sz r s c z (k (h.target m sz))

/-- The two-reserved-row assignment of Section 15. -/
theorem Held.bridge (p : Held M F U S N X) (q : Held M F W S' R X')
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart X X')
    (l : S.Nonempty → S' ≠ S) (k : N.Nonempty → R ≠ N)
    (link : Connector M F U W Z)
    (a : ∀ A ∈ X, ¬Touch A Z) (b : ∀ A ∈ X', ¬Touch A Z) :
    exposes S Z ∨ exposes S' Z := by
  rcases p with ⟨_,_,_,_,_,_,_,h⟩|⟨_,C,r,D,s,_,_,_,_,h⟩ <;>
    rcases q with ⟨_,_,_,_,_,_,_,g⟩|⟨_,J,c,K,d,_,_,_,_,g⟩
  · rcases h.join g m sz z link a b with i|i|i
    · exact .inl i
    · exact .inr i
    exact (l i.1 i.2).elim
  · exact .inl (g.against h m sz c d (apart_flip z) link.flip b a)
  · exact .inr (h.against g m sz r s z link a b)
  exact (h.no_bridge g m sz r s c d z (k (h.target m sz)) link a b).elim

theorem exposes.unique (m : Uniform 4 F) (n : S.card = 3)
    (l : exposes S Z) (k : exposes S C) (i : Z ∈ F) (j : C ∈ F) :
    Touch Z C :=
  touching_face (by rw [m _ i,m _ j]) (by rw [n,m _ i]) l.2 k.2

end Sauer.Anchors
