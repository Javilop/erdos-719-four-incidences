import AnclWheelCases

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

/-- A root contact together with a cyclic contact. Unless there
are two root contacts, the latter index is absent from H and its
tail is forced. The fourth point is therefore the successor. -/
theorem Duel.wheel_mixed (p : Duel M F U B I e d tail wing W R Y H)
    (q : Wheel M F U B I e d tail wing step pigment) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I) (w : k ∈ I) (n : i ≠ j)
    (r : i ≠ k) (s : j ≠ k)
    (a : Touch H (bar B e i)) (g : Touch H (wing j)) (t : Touch Y (wing k)) :
    2 ≤ (R ∩ I).card := by
  have h4 := sz _ p.right.privateAt.mem
  obtain ⟨he,hi,_,_,b,tb,hb⟩ := p.at_contact m sz u h4 a p.exterior.2 (p.external u).2.1
  by_cases z : j ∈ H
  · have l := tri_bar q.two h4 tb hb he z q.first (p.foreign v).1
      (fun f => p.index _ v (f ▸ p.root_tip.1))
    exact p.two_root m sz u v n a l
  obtain ⟨next,h₀⟩ := q.force v h4 g (p.external v).2.1
  have hj := h₀.resolve_left z
  have eq := four_eq h4 hb he hi hj (fun f => q.first (f ▸ tb))
    (fun f => (p.foreign u).1 (f ▸ tb)) (fun f => (p.foreign v).2.1 (f ▸ tb))
    (fun f => p.index _ u (f ▸ p.root_tip.1)) (fun f => p.outer _ v (f ▸ p.root_tip.1))
    (p.cross u v n).1
  have a₀ := p.root_tip.1
  have b₀ := p.core tb
  have m₀ := p.index _ w
  have l₀ := p.side _ v
  have kx : k ∉ H := by
    rw [eq]
    simp only [mem_insert,mem_singleton]
    grind
  have rot := (q.turn u v w n r s).resolve_left (fun o => kx (o.2.1 ▸ next))
  have no : tail k ∉ H := by
    have := p.outer _ w
    have := p.side _ w
    have := (p.cross v w s).2.2
    rw [eq]
    simp only [mem_insert,mem_singleton]
    grind
  apply False.elim
  refine p.deny q m sz w t (rot.2.1.symm ▸ z) no tb ?_ (.inl kx)
  rw [eq,rot.2.1]
  intro y j
  simp only [mem_insert,mem_singleton] at j ⊢
  grind

end Sauer.Anchors
