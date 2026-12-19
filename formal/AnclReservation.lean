import AnclSpotted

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
/-- A three-position source reserving its unique E row. All six
connectors used for the proof lie in the same live component. -/
structure Reservation (M F : Family α) (U B I : Finset α) (e d : α)
    (tail : α → α) (wing : α → Finset α) (S : Finset α) (X : Family α) : Prop
    extends Scene M F U B I e d tail wing S where
  empty : marks M F U = ∅
  fromRoot : ∀ i ∈ I, bar B e i ∈ X
  between : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → bar B i j ∈ X
  supported : ∀ i ∈ I, ∃ a s, Hub M F (bar B i (tail i)) X a s

theorem private_mark (m : MaximalSize F M) (sz : Uniform 4 F) (u : U ∈ M)
    (h : Private M F U P) : (marks M F U).Nonempty := by
  obtain ⟨d,s,v⟩ := Sauer.Exchanges.Triples.outside m sz u h.mem h.out h.hit
  exact ⟨d,marked.mpr ⟨v.hole,P,h,v.not_hole⟩⟩

theorem Reservation.other (p : Reservation M F U B I e d tail wing S X)
    (m : MaximalSize F M) (sz : Uniform 4 F) (v : marks M F W = ∅)
    (t : i ∈ I) : W ≠ bar B i (tail i) := by
  intro l
  have b := private_mark m sz (p.row t) (p.offer _ t).privateAt
  rw [← l,v] at b
  exact not_nonempty_empty b

theorem Reservation.separate (p : Reservation M F U B I e d tail wing S X)
    (q : Reservation M F W B' I' e' d' tail' wing' S' X') (m : MaximalSize F M)
    (sz : Uniform 4 F) (z : Apart X X') (v : i ∈ I) (w : j ∈ I') :
    bar B' j (tail' j) ≠ bar B i (tail i) := by
  intro t
  obtain ⟨a,s,h⟩ := p.supported i v
  obtain ⟨b,t',g⟩ := q.supported j w
  rw [t] at g
  exact h.disjoint g m sz z

theorem Reservation.join (p : Reservation M F U B I e d tail wing S X)
    (q : Reservation M F W B' I' e' d' tail' wing' S' X') (m : MaximalSize F M) (sz : Uniform 4 F)
    (z : Apart X X') (k : Connector M F U W Z)
    (c : ∀ A ∈ X, ¬Touch A Z) (c' : ∀ A ∈ X', ¬Touch A Z) :
    exposes S Z ∨ exposes S' Z ∨ S.Nonempty ∧ S' = S := by
  by_cases n : W = U
  · subst W
    exact .inr (.inr (p.coincide q.toScene m sz
      (fun _ u _ v => z _ (p.fromRoot _ u) _ (q.fromRoot _ v))))
  exact p.across q.toScene m sz k n
    (fun _ u => p.other m sz q.empty u) (fun _ u => q.other m sz p.empty u)
    (fun _ u _ v => p.separate q m sz z u v) (fun _ u => c _ (p.fromRoot _ u))
    (fun _ v => c' _ (q.fromRoot _ v))
    (fun _ w _ u h => z _ (p.fromRoot _ u) _ (q.fromRoot _ w) h.symm)
    (fun _ w _ u _ v r h => z _ (p.between _ u _ v r) _ (q.fromRoot _ w) h.symm)

end Sauer.Anchors
