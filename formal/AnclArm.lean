import AnclConsequence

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
/-- The exchange from one lateral position to another having the
same tip. The pivot W contains B and a. The other row has index h
and complementary point u. -/
structure Arm (M F : Family α) (W B : Finset α) (a x h u : α) : Prop where
  two : B.card = 2
  core : B ⊆ W
  pivot : a ∈ W
  gap : a ∉ B
  tip : x ∉ W
  index : h ∉ W
  tail : u ∉ W
  not_index : x ≠ h
  not_tail : x ≠ u
  offer : Offer M F W (bar B h u) (bar B a h) (bar B x u)

theorem Arm.contact (p : Arm M F W B a x h u) (sz : Uniform 4 F) (z : Y ∈ F)
    (b : B ⊆ Y) (l : a ∈ Y) : Touch (bar B a h) Y :=
  touching_face (by rw [sz _ p.offer.bridge.member,sz _ z]) (C := insert a B)
    (by rw [card_insert_of_notMem p.gap,p.two,sz _ p.offer.bridge.member])
    (subset_insert _ _) (insert_subset l b)

/-- A connector using a at the pivot can meet the private wing
only by meeting the arm connector. -/
theorem Arm.cross (p : Arm M F W B a x h u) (sz : Uniform 4 F) (z : Y ∈ F)
    (w : Touch W Y) (l : a ∈ Y) (n : ¬Touch (bar B a h) Y) :
    ¬Touch (bar B x u) Y := by
  intro t
  apply n
  apply p.contact sz z _ l
  intro b k
  by_contra v
  have b₀ : b ∈ bar B x u := mem_bar.mpr (.inr (.inr k))
  have nx : x ≠ b := fun f => p.tip (f.symm ▸ p.core k)
  have nu : u ≠ b := fun f => p.tail (f.symm ▸ p.core k)
  exact p.not_tail (w.symm.unique (t.keep b₀ v (mem_bar.mpr (.inr (.inl rfl))) nx)
    p.tip (t.keep b₀ v (mem_bar.mpr (.inl rfl)) nu) p.tail)

theorem Arm.other (p : Arm M F W B a x h u) (q : Arm M F W B' a x h' u')
    (sz : Uniform 4 F) (n : ¬Touch (bar B a h) (bar B' a h')) :
    ¬B ⊆ B' := fun k => n (p.contact sz q.offer.bridge.member
      (fun _ z => mem_bar.mpr (.inr (.inr (k z)))) (mem_bar.mpr (.inr (.inl rfl))))

/-- Two lateral exchanges from the same marked row in mutually
avoiding components force the same complementary point. -/
theorem Arm.coincide (p : Arm M F W B a x h u) (q : Arm M F W B' a x h' u')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (n : ¬Touch (bar B a h) (bar B' a h')) : u = u' := by
  have l := p.cross sz q.offer.bridge.member q.offer.bridge.left.2
    (mem_bar.mpr (.inr (.inl rfl))) n
  have r := q.cross sz p.offer.bridge.member p.offer.bridge.left.2
    (mem_bar.mpr (.inr (.inl rfl))) (fun z => n z.symm)
  have t := ((p.offer.blocks q.offer m n l).resolve_left r).symm
  by_contra d
  have u₀ : u ∉ bar B' x u' := fun v => (mem_bar.mp v).elim d
    (fun z => z.elim p.not_tail.symm (fun b => p.tail (q.core b)))
  apply p.other q sz n
  intro b k
  have a₀ := p.core k
  have g : b ≠ u := fun z => p.tail (z ▸ a₀)
  have c := t.keep (mem_bar.mpr (.inl rfl)) u₀ (mem_bar.mpr (.inr (.inr k))) g
  exact ((mem_bar.mp c).resolve_left (fun f => q.tail (f ▸ a₀))).resolve_left
    (fun f => q.tip (f ▸ a₀))

end Sauer.Anchors
