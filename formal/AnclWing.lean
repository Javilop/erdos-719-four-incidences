import AnclEnds
import AnclChain

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

structure Wing (M F : Family α) (row : β → Finset α) (Q : Finset β)
    (x : β) (P : Finset α) (d s : α) : Prop where
  here : x ∈ Q
  privateAt : Private M F (row x) P
  owner : Owner (row x) P d s

theorem Wing.hole_ne (p : Wing M F row Q x P d s) (q : Spokes M F row face Q B i j) :
    d ≠ j x := fun k => p.owner.not_hole (k.symm ▸ q.fresh_tail p.here p.privateAt)

theorem Wing.interior (p : Wing M F row Q x P d s) (q : Spokes M F row face Q B i j)
    (n : d ≠ i x) : d ∈ B :=
  ((q.at_row p.here).mp p.owner.hole).resolve_left (p.hole_ne q) |>.resolve_left n

theorem Wing.lateral_base (p : Wing M F row Q x P d s)
    (q : Spokes M F row face Q B i j) (l : d = i x) :
    B ⊆ P := by
  intro a k
  exact p.owner.mem.mpr (.inr ⟨fun z => q.tip x p.here ((z.trans l) ▸ k),q.spine p.here k⟩)

theorem Wing.lateral_away (p : Wing M F row Q x P d s)
    (q : Spokes M F row face Q B i j) (m : MaximalSize F M) (sz : Uniform 4 F)
    (l : d = i x) (v : y ∈ Q) : s ∉ row y := by
  intro k
  have n : s ∉ B := fun z => p.owner.new (q.spine p.here z)
  have t : Touch (row y) P := touching_face
    (by rw [sz _ (m.1 (q.member _ v)),sz _ p.privateAt.mem])
    (C := insert s B) (by rw [card_insert_of_notMem n,q.two,sz _ (m.1 (q.member _ v))])
    (insert_subset k (q.spine v))
    (insert_subset p.owner.fresh (p.lateral_base q l))
  exact p.owner.new ((p.privateAt.only _ (q.member _ v) t) ▸ k)

theorem Spokes.join_owner (q : Spokes M F row face Q B i j) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : x ∈ Q) (v : y ∈ Q) (n : x ≠ y) :
    Owner (row x) (face x ∪ face y) (j x) (i y) := by
  refine ⟨(q.outer u).2.1,q.away m sz v u n.symm (q.outer v).1 (q.tip _ v),?_⟩
  have r : j x ∉ face x := by rw [q.named _ u];exact q.tail _ u
  rw [q.owner _ u,erase_insert r]
  ext a
  simp only [mem_union,mem_insert,q.at_face u,q.at_face v]
  grind

theorem Wing.external (p : Wing M F row Q x P d s)
    (q : Spokes M F row face Q B i j) (m : MaximalSize F M) (sz : Uniform 4 F)
    (v : y ∈ Q) (n : x ≠ y) (a : s ≠ i y) : ¬Touch P (face x ∪ face y) :=
  apart p.owner (q.join_owner m sz p.here v n) (p.hole_ne q) a

end Sauer.Anchors
