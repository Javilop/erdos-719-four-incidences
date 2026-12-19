import AnclAllocation
import AnclTwins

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
theorem Scene.short (p : Scene M F U B I e d tail wing S) (l : i ∈ I) :
    (marks M F (bar B i (tail i))).card ≤ 1 := by
  refine (card_le_card ?_).trans (p.offer _ l).privateAt.hit.1
  intro a t
  obtain ⟨k,P,h,n⟩ := marked.mp t
  rw [p.unique _ l _ h] at n
  exact mem_sdiff.mpr ⟨k,n⟩

theorem Anchor.long (p : Anchor M F U N C D d t u v) (m : MaximalSize F M) (sz : Uniform 4 F)
    (k : (marks M F W).card ≤ 1) : W ≠ N := by
  rintro rfl
  have t := (card_le_card p.full).trans k
  rw [sz _ (m.1 p.first.flip.left.1)] at t
  omega

theorem Anchor.diff_empty (p : Anchor M F U N C D d t u v) (m : MaximalSize F M) (sz : Uniform 4 F)
    (k : marks M F W = ∅) : W ≠ N := p.long m sz (by rw [k];simp)

theorem Anchor.diff_ordinary (p : Anchor M F U N C D d t u v) (q : Reservation M F W B' I' e' d' tail' wing' S' X')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (r : C ∈ X) (s : D ∈ X) (z : Apart X X') : U ≠ W := by
  rintro rfl
  obtain ⟨i,l⟩ := card_pos.mp (show 0 < I'.card by rw [q.three];decide)
  exact p.incompatible m sz (q.offer _ l) (p.long m sz (q.short l))
    (q.wing_free l).symm (z _ r _ (q.fromRoot _ l)) (z _ s _ (q.fromRoot _ l))

theorem Anchor.diff_anchor (p : Anchor M F U N C D d t u v) (q : Anchor M F W R J K d' t' u' v')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (r : C ∈ X) (s : D ∈ X) (l : J ∈ X') (z : Apart X X') (n : R ≠ N) :
    U ≠ W := by
  rintro rfl
  obtain ⟨a,w⟩ := card_pos.mp (show 0 < (U ∩ R).card by rw [(q.enter m sz).2.2];decide)
  exact p.incompatible m sz (q.choose m sz w) n q.diff (z _ r _ l) (z _ s _ l)

theorem Anchor.no_bridge (p : Anchor M F U N C D d t u v) (q : Anchor M F W R J K d' t' u' v')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (r : C ∈ X) (s : D ∈ X) (l : J ∈ X') (g : K ∈ X') (z : Apart X X') (n : R ≠ N)
    (link : Connector M F U W Z)
    (a : ∀ A ∈ X, ¬Touch A Z) (b : ∀ A ∈ X', ¬Touch A Z) : False := by
  have i : ({C,D} : Family α) ⊆ X := insert_subset r (singleton_subset_iff.mpr s)
  have j : ({J,K} : Family α) ⊆ X' := insert_subset l (singleton_subset_iff.mpr g)
  have h : Twins M F U N C D W R J K Z :=
    ⟨link,p.diff_empty m sz (q.empty m sz),p.diff_anchor q m sz r s l z n,n,
      (q.diff_empty m sz (p.empty m sz)).symm,
      (fun _ u h => a _ (i u) h.symm),(fun _ u h => b _ (j u) h.symm),
      (fun _ u _ w => z _ (i u) _ (j w))⟩
  exact h.impossible p q m sz

end Sauer.Anchors
