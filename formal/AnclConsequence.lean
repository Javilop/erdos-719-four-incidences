import AnclScene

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
/-- Two reservations of one row must have the same nonempty
common face. -/
theorem Scene.coincide (p : Scene M F U B I e d tail wing S)
    (q : Scene M F U B' I' e' d' tail' wing' S')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (c : ∀ i ∈ I, ∀ j ∈ I', ¬Touch (bar B e i) (bar B' e' j)) :
    S.Nonempty ∧ S' = S := by
  have claim (j) (l : j ∈ I') := p.force m sz (q.offer _ l)
    (q.wing_free l).symm (fun _ u => c _ u _ l)
  have v : S.Nonempty := by
    obtain ⟨j,l⟩ := card_pos.mp (show 0 < I'.card by rw [q.three];decide)
    exact (claim j l).elim And.left And.left
  refine ⟨v,?_⟩
  obtain ⟨x,g,rfl⟩ := p.lateral v
  by_contra n
  have off : ¬insert x B ⊆ U := fun t => g.out (t (mem_insert_self _ _))
  obtain ⟨j,l,r,s⟩ := avoid_two q.three
    (fun j => insert x B ⊆ bar B' e' j) (fun j => insert x B ⊆ wing' j)
    (fun _ _ _ _ => q.single_bridge off)
    (fun _ u _ w => q.rare sz g.triple n u w)
  exact (claim j l).elim (fun k => r k.2) (fun k => s k.2)

/-- A connector between two distinct reservations. The only
alternatives are a visible face or two sources paid as one group. -/
theorem Scene.across (p : Scene M F U B I e d tail wing S)
    (q : Scene M F W B' I' e' d' tail' wing' S')
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Connector M F U W Z)
    (n : W ≠ U)
    (fw : ∀ i ∈ I, W ≠ bar B i (tail i))
    (fu : ∀ j ∈ I', U ≠ bar B' j (tail' j))
    (fr : ∀ i ∈ I, ∀ j ∈ I', bar B' j (tail' j) ≠ bar B i (tail i))
    (c : ∀ i ∈ I, ¬Touch (bar B e i) Z) (c' : ∀ j ∈ I', ¬Touch (bar B' e' j) Z)
    (a : ∀ j ∈ I', ∀ i ∈ I, ¬Touch (bar B' e' j) (bar B e i))
    (b : ∀ j ∈ I', ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ¬Touch (bar B' e' j) (bar B i k)) :
    exposes S Z ∨ exposes S' Z ∨ S.Nonempty ∧ S' = S := by
  by_contra! h
  have play : ∀ j ∈ I', Duel M F U B I e d tail wing W
      (bar B' j (tail' j)) (bar B' e' j) (wing' j) := by
    intro j l
    exact p.duel m sz z (q.offer _ l) n (fu _ l).symm (q.wing_free l).symm fw
      (fun i r => fr i r j l) (fun _ u t => c _ u t.symm)
      (fun _ u t => p.remove m sz z u (fw _ u) h.1 t.symm)
      (fun t => c' _ l t.symm) (fun t => q.remove m sz z.flip l (fu _ l) h.2.1 t.symm)
      (a _ l) (b _ l)
  rcases p.shape with ⟨x,g,rfl⟩|⟨step,pigment,g,_⟩
  · have ne := h.2.2 (insert_nonempty _ _)
    exact g.no_duels q.toSource m sz (fun _ u _ w => q.rare sz g.triple ne u w) play
  exact g.no_duels q.toSource m sz z c play

end Sauer.Anchors
