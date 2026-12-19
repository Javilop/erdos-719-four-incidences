import AnclCompanion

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
variable {Y₀ Y₁ : Family α} {a' w' : α}
theorem Along.second (p : Along M F U B I e d tail wing x W a w)
    (sz : Uniform 4 F) : w = d := by
  have n : w ∉ insert a B := by
    intro k
    have l := sz _ p.cross.member
    rw [bar,insert_eq_of_mem k,card_insert_of_notMem p.outer_gap,p.two] at l
    omega
  have neq : w ≠ e := by
    intro z
    obtain ⟨i,k⟩ := card_pos.mp (show 0 < I.card by rw [p.three];decide)
    apply p.apart i k
    refine touching_face (by rw [sz _ p.cross.member,sz _ (p.offer _ k).bridge.member])
      (C := insert e B) (by rw [card_insert_of_notMem p.first,p.two,sz _ p.cross.member])
      (insert_subset (mem_bar.mpr (.inl z.symm)) ?_) (subset_insert _ _)
    exact fun _ u => mem_bar.mpr (.inr (.inr u))
  have g := p.next
  rw [p.root,mem_bar] at g
  exact g.resolve_right (fun k => k.elim neq (fun l => n (mem_insert_of_mem l)))

/-- Two companions of the same source would both need the
second face of U through the base pair. -/
theorem Companion.unique (p : Companion M F W U B a x h u w X X') (q : Companion M F T U B b y h' u' w' Y₀ Y₁)
    (sz : Uniform 4 F) (z : Apart X' Y₁) (g : Apart X Y₁) : False := by
  obtain ⟨I,e,d,_,_,r,c⟩ := p.source
  obtain ⟨_,_,_,_,_,s,_⟩ := q.source
  have second := r.second sz
  have k := s.next
  rw [r.root,mem_bar] at k
  rcases k with l|l|l
  · have eq := second.trans l.symm
    apply z _ p.onBridge _ q.onBridge
    refine touching_face (by rw [sz _ r.cross.member,sz _ s.cross.member])
      (C := insert w B) (by rw [sz _ r.cross.member,second,card_insert_of_notMem r.root_tip.2.2.2,r.two]) ?_ ?_
    · exact insert_subset (mem_bar.mpr (.inl rfl)) (fun _ u => mem_bar.mpr (.inr (.inr u)))
    exact insert_subset (mem_bar.mpr (.inl eq)) (fun _ u => mem_bar.mpr (.inr (.inr u)))
  · obtain ⟨i,h⟩ := card_pos.mp (show 0 < I.card by rw [r.three];decide)
    apply g _ (c _ h) _ q.onBridge
    exact touching_face (by rw [sz _ (r.offer _ h).bridge.member,sz _ s.cross.member])
      (C := insert e B) (by rw [card_insert_of_notMem r.first,r.two,
        sz _ (r.offer _ h).bridge.member]) (subset_insert _ _)
      (insert_subset (mem_bar.mpr (.inl l.symm)) (fun _ u => mem_bar.mpr (.inr (.inr u))))
  exact s.root_tip.2.2.2 ((s.second sz) ▸ l)

end Sauer.Anchors
