import AnclAlong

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
variable {j' : α}
theorem Along.sections (p : Along M F U B I e d tail wing x W a w)
    (m : MaximalSize F M) (sz : Uniform 4 F) (l : i ∈ I) (y : W ≠ bar B i (tail i)) :
    bar B e i ∩ W ⊆ B ∧ bar B x (tail i) ∩ W ⊆ B := by
  have n := p.cross.flip.left.1
  have r := whole_pair m sz p.two p.member n p.other p.core p.spine
  have h := whole_pair m sz p.two (p.row l) n y.symm
    (fun _ k => mem_bar.mpr (.inr (.inr k))) p.spine
  constructor
  · intro b k
    obtain ⟨v,f⟩ := mem_inter.mp k
    rcases mem_bar.mp v with t|t|t
    · exact h (mem_inter.mpr ⟨mem_bar.mpr (.inr (.inl t)),f⟩)
    · exact r (mem_inter.mpr ⟨t.symm ▸ p.root_tip.1,f⟩)
    exact t
  intro b k
  obtain ⟨v,f⟩ := mem_inter.mp k
  rcases mem_bar.mp v with t|t|t
  · exact h (mem_inter.mpr ⟨mem_bar.mpr (.inl t),f⟩)
  · exact (p.offW (t ▸ f)).elim
  exact t

theorem Along.no_core (p : Along M F U B I e d tail wing x W a w) (q : Arm M F W A a x h u)
    (sz : Uniform 4 F) (f : ¬Touch (bar B a w) (bar A a h)) :
    ¬B ⊆ bar A a h ∧ ¬A ⊆ B := by
  have g : ¬B ⊆ bar A a h := by
    intro t
    apply f
    exact touching_face (by rw [sz _ p.cross.member,sz _ q.offer.bridge.member])
      (C := insert a B) (by rw [card_insert_of_notMem p.outer_gap,p.two,sz _ p.cross.member])
      (subset_insert _ _) (insert_subset (mem_bar.mpr (.inr (.inl rfl))) t)
  refine ⟨g,?_⟩
  intro k
  have eq := eq_of_subset_of_card_le k (by rw [q.two,p.two])
  apply g
  intro b t
  exact mem_bar.mpr (.inr (.inr (eq.symm ▸ t)))

theorem Along.no_hit (p : Along M F U B I e d tail wing x W a w) (q : Arm M F W A a x h u)
    (sz : Uniform 4 F) (f : ¬Touch (bar B a w) (bar A a h)) :
    ¬Touch (bar B x (tail i)) (bar A a h) := by
  intro t
  have no : x ∉ bar A a h := fun g => (mem_bar.mp g).elim q.not_index
    (fun z => z.elim (fun k => p.offW (k.symm ▸ p.gap)) (fun e => p.offW (q.core e)))
  apply (p.no_core q sz f).1
  intro b l
  exact t.keep (mem_bar.mpr (.inr (.inl rfl))) no (mem_bar.mpr (.inr (.inr l)))
    (fun k => p.off (k ▸ l))

end Sauer.Anchors
