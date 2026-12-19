import AnclCommon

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

/-- Every hit by the second connector on a cyclic replacement must
use its index successor and its tail. -/
theorem Duel.wheel_tail (p : Duel M F U B I e d tail wing W R Y H)
    (q : Wheel M F U B I e d tail wing step pigment) (_m : MaximalSize F M)
    (sz : Uniform 4 F) (a : i ∈ I) (h : Touch Y (wing i)) :
    step i ∈ Y ∧ tail i ∈ Y := by
  have y4 := sz _ p.right.bridge.member
  obtain ⟨s,t⟩ := q.force a y4 h (p.external a).1
  refine ⟨s,?_⟩
  by_contra miss
  have f : tail i ∈ wing i := by rw [q.form _ a];simp
  have r : pigment i ∈ Y :=
    h.symm.keep f miss (by rw [q.form _ a];simp)
      (fun z => (p.foreign a).2.1 (z ▸ q.colour _ a))
  have g := q.next _ a
  exact p.inside _ a _ g (q.change _ a).symm
    (tri_bar p.two y4 (q.colour _ a) r (t.resolve_right miss) s
      (p.foreign a).1 (p.foreign g).1 (q.change _ a).symm)

/-- Two such hits would put four distinct points outside U in Y.
But the contact with W already takes a point of U. -/
theorem Duel.wheel_once (p : Duel M F U B I e d tail wing W R Y H)
    (q : Wheel M F U B I e d tail wing step pigment) (m : MaximalSize F M)
    (sz : Uniform 4 F) (a : i ∈ I) (b : j ∈ I)
    (g : Touch Y (wing i)) (h : Touch Y (wing j)) : i = j := by
  by_contra n
  obtain ⟨v,t⟩ := p.wheel_tail q m sz a g
  obtain ⟨w,r⟩ := p.wheel_tail q m sz b h
  have u := q.next _ a
  have z := q.next _ b
  have eq := four_eq (sz _ p.right.bridge.member) v w t r
    (fun e => n (q.injective a b e))
    (fun e => p.side _ a (e ▸ u)) (fun e => p.side _ b (e ▸ u))
    (fun e => p.side _ a (e ▸ z)) (fun e => p.side _ b (e ▸ z)) (p.cross a b n).2.2
  obtain ⟨d,k,l⟩ := p.on_root
  rw [eq] at l
  have t₀ := (mem_inter.mp k).2
  have r₀ := p.index _ u
  have r₁ := p.index _ z
  have r₂ := p.outer _ a
  have r₃ := p.outer _ b
  simp only [mem_insert,mem_singleton] at l
  grind

/-- If the second connector contains a point of B and an index,
the other root index, all other indices and its own tail are excluded. -/
theorem Duel.wheel_forbid (p : Duel M F U B I e d tail wing W R Y H)
    (sz : Uniform 4 F) (a : i ∈ I) (b₀ : b ∈ B) (u : b ∈ Y) (v : i ∈ Y) :
    e ∉ Y ∧ tail i ∉ Y ∧ ∀ j ∈ I, j ∈ Y → i = j := by
  have y4 := sz _ p.right.bridge.member
  have n := (p.foreign a).1
  refine ⟨fun z => p.free _ a (tri_bar p.two y4 b₀ u z v p.first n
    (fun f => p.index _ a (f ▸ p.root_tip.1))),?_,?_⟩
  · exact fun z => (p.external a).1 (tri_bar p.two y4 b₀ u v z n
      (p.foreign a).2.1 (p.foreign a).2.2.symm)
  intro j k t
  exact Classical.byContradiction fun diff => p.inside _ a _ k diff
    (tri_bar p.two y4 b₀ u v t n (p.foreign k).1 diff)

end Sauer.Anchors
