import AnclDistinct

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
/-- The anchor end of an ordinary bridge leaves only the
common-face alternative at the opposite end. -/
theorem Anchor.against (p : Anchor M F U N C D d t u v) (q : Reservation M F W B' I' e' d' tail' wing' S' X')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (r : C ∈ X) (s : D ∈ X) (z : Apart X X')
    (link : Connector M F U W Z)
    (a : ∀ A ∈ X, ¬Touch A Z) (b : ∀ A ∈ X', ¬Touch A Z) :
    exposes S' Z := by
  by_contra off
  have wu := p.diff_empty m sz q.empty
  have f (i) (l : i ∈ I') :
      Fork M F U N C D W (bar B' i (tail' i)) Z (bar B' e' i) (wing' i) := by
    have d := q.other m sz (p.empty m sz) l
    exact ⟨link,q.offer _ l,wu,p.diff_ordinary q m sz r s z,p.long m sz (q.short l),
      d.symm,q.wing_free l,a _ r,a _ s,z _ r _ (q.fromRoot _ l),z _ s _ (q.fromRoot _ l),
      fun k => b _ (q.fromRoot _ l) k.symm,fun k => q.remove m sz link.flip l d off k.symm⟩
  obtain ⟨i,l⟩ := card_pos.mp (show 0 < I'.card by rw [q.three];decide)
  have w := (f i l).bounds p m sz
  exact q.limit m sz w.1 w.2.1 (fun _ j => ((f _ j).bounds p m sz).2.2.1.ge)

/-- A reserved row carries the nonempty three-point face S only
in the lateral case, and the nonempty four-point recipient N
only in the auxiliary case. The indices are empty otherwise. -/
def Held (M F : Family α) (U S N : Finset α) (X : Family α) : Prop :=
  (N = ∅ ∧ ∃ B I e d tail wing, Reservation M F U B I e d tail wing S X) ∨
    (S = ∅ ∧ ∃ C ∈ X, ∃ D ∈ X, ∃ d t u v, Anchor M F U N C D d t u v)

theorem Held.empty (p : Held M F U S N X) (m : MaximalSize F M) (sz : Uniform 4 F) :
    marks M F U = ∅ := by
  rcases p with ⟨_,_,_,_,_,_,_,q⟩|⟨_,_,_,_,_,_,_,_,_,q⟩
  · exact q.empty
  exact q.empty m sz

theorem Held.triple (p : Held M F U S N X) (h : S.Nonempty) : S.card = 3 := by
  rcases p with ⟨_,_,_,_,_,_,_,q⟩|⟨rfl,_⟩
  · obtain ⟨_,g,rfl⟩ := q.lateral h
    exact g.triple
  exact (not_nonempty_empty h).elim

theorem Held.recipient (p : Held M F U S N X) (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : N.Nonempty) : N.card = 4 := by
  rcases p with ⟨rfl,_⟩|⟨_,_,_,_,_,_,_,_,_,q⟩
  · exact (not_nonempty_empty h).elim
  exact sz _ (m.1 q.first.flip.left.1)

end Sauer.Anchors
