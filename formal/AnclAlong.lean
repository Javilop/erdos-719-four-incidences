import AnclPrepare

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
/-- The common pair B is the full intersection of two distinct
packing rows containing it. -/
theorem whole_pair (m : MaximalSize F M) (sz : Uniform 4 F) (t : B.card = 2)
    (u : U ∈ M) (v : W ∈ M) (n : U ≠ W) (p : B ⊆ U) (q : B ⊆ W) :
    U ∩ W ⊆ B := by
  have eq := eq_of_subset_of_card_le (subset_inter p q) ((ground_far m sz u v n).trans t.ge)
  exact eq.ge

theorem Arm.avoid (q : Arm M F W A a x h u) (s : ¬A ⊆ B) (t : T ∩ W ⊆ B)
    (m : x ∉ T ∨ u ∉ T) : ¬Touch T (bar A x u) := by
  intro l
  apply s
  intro b k
  have w := q.core k
  have p : b ∈ bar A x u := mem_bar.mpr (.inr (.inr k))
  refine t (mem_inter.mpr ⟨?_,w⟩)
  rcases m with i|i
  · exact l.symm.keep (mem_bar.mpr (.inr (.inl rfl))) i p (fun z => q.tip (z ▸ w))
  exact l.symm.keep (mem_bar.mpr (.inl rfl)) i p (fun z => q.tail (z ▸ w))

/-- The connector from a released row W to its reserved row U
shares its base pair with the source at U. -/
structure Along (M F : Family α) (U B I : Finset α) (e d : α)
    (tail : α → α) (wing : α → Finset α) (x : α) (W : Finset α) (a w : α) : Prop
    extends Slope M F U B I e d tail wing x where
  spine : B ⊆ W
  gap : a ∈ W
  outer_gap : a ∉ B
  offW : x ∉ W
  next : w ∈ U
  other : U ≠ W
  cross : Connector M F U W (bar B a w)
  apart : ∀ i ∈ I, ¬Touch (bar B a w) (bar B e i)

theorem Along.spare (p : Along M F U B I e d tail wing x W a w) (t : α) :
    ∃ i ∈ I, W ≠ bar B i (tail i) ∧ tail i ≠ t := by
  obtain ⟨i,u,v,h⟩ := avoid_two p.three
    (fun i => W = bar B i (tail i)) (fun i => tail i = t)
    (fun _ l _ r f g => p.index_inj l r (f.symm.trans g))
    (fun _ l _ r f g => p.inj l r (f.trans g.symm))
  exact ⟨i,u,v,h⟩

theorem Along.missing (p : Along M F U B I e d tail wing x W a w) : x ∉ bar B a w := by
  intro h
  exact (mem_bar.mp h).elim (fun k => p.out (k.symm ▸ p.next))
    (fun z => z.elim (fun k => p.offW (k.symm ▸ p.gap)) p.off)

end Sauer.Anchors
