import AnclSpotted
import AnclReservation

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
/-- Data for a released S mark. There is only one private
replacement, and all its costs are paid by the face S. -/
def Released (M F : Family α) (W S : Finset α) (X : Family α) : Prop :=
  ∃ a s, FreeArms M F W X a s ∧ ∃ P, Private M F W P ∧ Owner W P a s ∧
    (∀ T, Private M F W T → T = P) ∧ S ⊆ P

theorem Slope.off_row (p : Slope M F U B I e d tail wing x) (t : i ∈ I) :
    x ∉ bar B i (tail i) := (p.on_support t).new

theorem Source.mate (p : Source M F U B I e d tail wing)
    (u : i ∈ I) (v : j ∈ I) (n : i ≠ j) :
    Owner (bar B j (tail j)) (bar B i j) (tail j) i := by
  have t := (p.foreign v).2
  have f : tail j ∉ insert j B := by rw [mem_insert,not_or];exact ⟨t.2,t.1⟩
  refine ⟨mem_bar.mpr (.inl rfl),?_,?_⟩
  · intro l
    exact (mem_bar.mp l).elim (p.cross u v n).1 (fun z => z.elim n (p.foreign u).1)
  rw [bar_symm B i j,bar,bar,erase_insert f]

theorem Slope.arm (p : Slope M F U B I e d tail wing x)
    (u : i ∈ I) (v : j ∈ I) (n : i ≠ j) :
    Arm M F (bar B i (tail i)) B i x j (tail j) := by
  have o := p.on_support v
  have h := p.mate u v n
  have q : Offer M F (bar B i (tail i)) (bar B j (tail j)) (bar B i j) (wing j) :=
    ⟨p.link _ u _ v n,(p.offer _ v).privateAt,
      apart h o (p.foreign v).2.2 (fun z => p.missingIndex (z ▸ u))⟩
  rw [p.formula _ v] at q
  exact ⟨p.two,(fun _ t => mem_bar.mpr (.inr (.inr t))),mem_bar.mpr (.inr (.inl rfl)),
    (p.foreign u).1,p.off_row u,(p.mate v u n.symm).new,
    (fun z => (mem_bar.mp z).elim (p.cross v u n.symm).2.2
      (fun l => l.elim (p.cross v u n.symm).2.1 (p.foreign v).2.1)),
    (fun f => p.missingIndex (f.symm ▸ v)),p.no_tail _ v,q⟩

theorem Reservation.release (p : Reservation M F U B I e d tail wing S X)
    (s : S.Nonempty) (t : i ∈ I) : Released M F (bar B i (tail i)) S X := by
  obtain ⟨x,g,rfl⟩ := p.lateral s
  refine ⟨i,x,?_,wing i,(p.offer _ t).privateAt,g.on_support t,p.unique _ t,?_⟩
  · intro b
    obtain ⟨j,l,n,k⟩ := avoid_two p.three (fun j => i = j) (fun j => tail j = b)
      (fun _ _ _ _ a c => a.symm.trans c) (fun _ u _ v a c => p.inj u v (a.trans c.symm))
    exact ⟨_,_,_,g.arm t l n,p.between _ t _ l n,k⟩
  rw [g.formula _ t]
  exact subset_insert _ _

end Sauer.Anchors
