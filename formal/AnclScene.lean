import AnclConfront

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
/-- The extra face of a source is empty in the cyclic case. -/
def exposes (S Z : Finset α) : Prop := S.Nonempty ∧ S ⊆ Z

structure Scene (M F : Family α) (U B I : Finset α) (e d : α)
    (tail : α → α) (wing : α → Finset α) (S : Finset α) : Prop
    extends Source M F U B I e d tail wing where
  unique : ∀ i ∈ I, ∀ T, Private M F (bar B i (tail i)) T → T = wing i
  shape : (∃ x, Slope M F U B I e d tail wing x ∧ S = insert x B) ∨
    (∃ step pigment, Wheel M F U B I e d tail wing step pigment ∧ S = ∅)

theorem Scene.rare (p : Scene M F U B I e d tail wing S)
    (sz : Uniform 4 F) (t : A.card = 3) (n : S ≠ A)
    (u : i ∈ I) (v : j ∈ I) (a : A ⊆ wing i) (b : A ⊆ wing j) : i = j := by
  rcases p.shape with ⟨x,g,rfl⟩|⟨step,pigment,g,_⟩
  · exact g.single_face t n u v a b
  exact g.single_face sz t u v a b

theorem Scene.remove (p : Scene M F U B I e d tail wing S)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (z : Connector M F U W Z) (u : i ∈ I)
    (ne : W ≠ bar B i (tail i)) (off : ¬exposes S Z) : ¬Touch (wing i) Z := by
  rcases p.shape with ⟨x,g,rfl⟩|⟨step,pigment,g,_⟩
  · exact g.bridge m sz z u ne (fun v => off ⟨insert_nonempty _ _,v⟩)
  exact g.bridge z u

theorem Scene.force (p : Scene M F U B I e d tail wing S)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (o : Offer M F U W Z H) (n : U ≠ W)
    (c : ∀ i ∈ I, ¬Touch (bar B e i) Z) :
    exposes S Z ∨ exposes S H := by
  rcases p.shape with ⟨x,g,rfl⟩|⟨step,pigment,g,_⟩
  · rcases g.second m sz o n c p.unique with f|f
    · exact .inl ⟨insert_nonempty _ _,f⟩
    exact .inr ⟨insert_nonempty _ _,f⟩
  exact (g.second m sz o n c p.unique).elim

theorem Scene.lateral (p : Scene M F U B I e d tail wing S)
    (v : S.Nonempty) : ∃ x, Slope M F U B I e d tail wing x ∧ S = insert x B := by
  rcases p.shape with h|⟨_,_,_,rfl⟩
  · exact h
  exact (not_nonempty_empty v).elim

end Sauer.Anchors
