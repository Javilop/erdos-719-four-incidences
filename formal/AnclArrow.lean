import AnclArm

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
/-- The arrow out of an interior position. It adds the common
private tip x to the pivot W. Its replacement has three points
outside W and adds the point s to the next supporting row. -/
structure Arrow (M F : Family α) (W R C H : Finset α) (a x s : α) : Prop where
  offer : Offer M F W R C H
  gap : a ∈ C
  enters : x ∈ C
  next : x ∈ R
  tip : x ∉ W
  fresh : s ∉ W
  other : s ≠ x
  owner : ∃ d, Owner R H d s
  far : 3 ≤ (H \ W).card

theorem Arrow.meet (p : Arrow M F W R C H a x s) (q : Arrow M F W N Y P a x t)
    (m : MaximalSize F M) (sz : Uniform 4 F) : Touch C Y := by
  obtain ⟨d,f,j⟩ := Sauer.Exchanges.Triples.outside m sz
    p.offer.bridge.left.1 p.offer.bridge.member p.offer.bridge.outside p.offer.bridge.left.2
  obtain ⟨g,b,k⟩ := Sauer.Exchanges.Triples.outside m sz
    q.offer.bridge.left.1 q.offer.bridge.member q.offer.bridge.outside q.offer.bridge.left.2
  have n := (j.mem.mp p.enters).resolve_right (fun k => p.tip k.2)
  have l := (k.mem.mp q.enters).resolve_right (fun k => q.tip k.2)
  subst f
  subst b
  exact j.new_inj k

theorem Arrow.skip (p : Arrow M F W R C H a x s) (t : Touch W Y) : ¬Touch H Y := by
  intro l
  have sub : H \ W ⊆ H \ Y ∪ Y \ W := by
    intro b k
    obtain ⟨u,v⟩ := mem_sdiff.mp k
    by_cases w : b ∈ Y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨w,v⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨u,w⟩)
  have b := p.far.trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add l.1 t.2)))
  omega

/-- At a mixed pivot the complementary point is forced to be
the next index of the arrow. This proof uses only privacy. -/
theorem Arm.follow (p : Arm M F W B a x h u) (q : Arrow M F W R C H a x s)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (n : ¬Touch (bar B a h) C) : s = u := by
  have l := p.cross sz q.offer.bridge.member q.offer.bridge.left.2 q.gap n
  have t := ((p.offer.blocks q.offer m n l).resolve_left (q.skip p.offer.bridge.left.2)).symm
  obtain ⟨d,o⟩ := q.owner
  have no : ¬Touch (bar B x u) R := by
    intro k
    have r := p.offer.privateAt.only _ q.offer.bridge.flip.left.1 k.symm
    have i : x ∈ bar B h u := r ▸ q.next
    exact (mem_bar.mp i).elim p.not_tail
      (fun z => z.elim p.not_index (fun b => p.tip (p.core b)))
  have g := (blocker (sz _ (m.1 q.offer.bridge.flip.left.1)) (sz _ p.offer.privateAt.mem)
    o no t).1
  exact (mem_bar.mp g).resolve_right
    (fun z => z.elim q.other (fun b => q.fresh (p.core b)))

end Sauer.Anchors
