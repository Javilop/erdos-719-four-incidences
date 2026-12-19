import AnclWheelDouble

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

/-- The supporting row across a cyclic source contains two of
the three indices. In particular there cannot be two such rows
with disjoint exterior pairs outside a common base that avoids I. -/
theorem Duel.wheel_bound (p : Duel M F U B I e d tail wing W R Y H)
    (q : Wheel M F U B I e d tail wing step pigment) (m : MaximalSize F M)
    (sz : Uniform 4 F) : 2 ≤ (R ∩ I).card := by
  by_cases h : ∀ i ∈ I, ¬Touch Y (wing i)
  · exact p.all_root (q.force_all m sz (sz _ p.right.privateAt.mem)
      p.exterior.2 (fun _ u => (p.external u).2.1)
      (fun i u => (p.block _ u).resolve_left (h i u)))
  push Not at h
  obtain ⟨k,w,t⟩ := h
  obtain ⟨i,u',j,v',n⟩ := one_lt_card.mp (show 1 < (I.erase k).card by
    rw [card_erase_of_mem w,p.three];decide)
  obtain ⟨r,u⟩ := mem_erase.mp u'
  obtain ⟨s,v⟩ := mem_erase.mp v'
  have a := (p.block _ u).resolve_left (fun g => r (p.wheel_once q m sz u w g t))
  have b := (p.block _ v).resolve_left (fun g => s (p.wheel_once q m sz v w g t))
  rcases a with a|a <;> rcases b with b|b
  · exact p.two_root m sz u v n a b
  · exact p.wheel_mixed q m sz u v w n r s a b t
  · exact p.wheel_mixed q m sz v u w n.symm s r b a t
  rcases q.turn u v w n r s with ⟨x,y,z⟩|⟨x,y,z⟩
  · exact p.wheel_double q m sz u v w n r s x y z a b t
  exact p.wheel_double q m sz v u w n.symm s r z x y b a t

end Sauer.Anchors
