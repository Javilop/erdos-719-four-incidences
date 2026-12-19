import AnclFork

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
open Sauer.Products

/-- Any point of the old row in both endpoint rows remains
available as an omission. -/
theorem Anchor.protect (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z4 : Z.card = 4)
    (f : ¬Touch Z N) (i : W ∈ M) (n : W ≠ N) (l : Touch W Z) (k : a ∈ W ∩ N) :
    ¬Touch Z (insert v (N.erase a)) := by
  intro b
  obtain ⟨aw,an⟩ := mem_inter.mp k
  have g : Hinders N v Z := ⟨_,an,b⟩
  have t := (g.retain h m sz z4 f i n l).2 (mem_inter.mpr ⟨aw,mem_insert_of_mem an⟩)
  exact avoid_owner (sz _ (m.1 h.first.flip.left.1)) z4 ⟨an,h.crown.out,rfl⟩ f t b

theorem Fork.clean (p : Fork M F U N C D W R Z Y H) (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) (e : ¬Hinders N v Z) :
    Hinders N v Y ∧ Hinders N v H := by
  have step {C D : Finset α} {t u : α} (g : Fork M F U N C D W R Z Y H)
      (b : Anchor M F U N C D d t u v) (q : ¬Touch C H) :
      Hinders N v Y ∧ Hinders N v H := by
    obtain ⟨a,i,j,d⟩ := b.free m sz (sz _ p.offer.privateAt.mem) (p.away h).2.2.1
    obtain ⟨a',i',j',d'⟩ := b.free m sz (sz _ p.offer.bridge.member) (p.away h).2.1
    exact ⟨⟨a,i,Classical.byContradiction fun y =>
      g.stop m j q (fun l => e ⟨_,i,l⟩) y d⟩,
      ⟨a',i',Classical.byContradiction fun b' =>
        g.stop m j' q (fun l => e ⟨_,i',l⟩) d' b'⟩⟩
  exact (p.clear h m sz).elim (step p h) (step p.flip h.flip)

theorem Fork.block (p : Fork M F U N C D W R Z Y H) (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) : Hinders N v H := by
  by_cases e : Hinders N v Z
  · obtain ⟨_,a,i,j⟩ := h.roots m sz p.link p.hn p.hu e
    have y := h.protect m sz (sz _ p.offer.bridge.member) (p.away h).2.1
      p.link.flip.left.1 p.hn p.offer.bridge.left.2 (mem_inter.mpr ⟨j,(mem_inter.mp i).2⟩)
    exact ⟨_,(mem_inter.mp i).2,Classical.byContradiction (p.excluded h m sz i y)⟩
  exact (p.clean h m sz e).2

/-- All members of the supporting row R in the five-set avoid
U ∩ N. This is the shared source of the two-element bound. -/
theorem Fork.off_base (p : Fork M F U N C D W R Z Y H)
    (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) : Disjoint (U ∩ N) R := by
  refine disjoint_left.mpr ?_
  intro a i j
  have r := p.offer.bridge.flip.left.1
  have t : a ∈ R ∩ N := mem_inter.mpr ⟨j,(mem_inter.mp i).2⟩
  exact p.excluded h m sz i (h.protect m sz (sz _ p.offer.bridge.member)
    (p.away h).2.1 r p.rn p.offer.bridge.flip.left.2 t)
    (h.protect m sz (sz _ p.offer.privateAt.mem) (p.away h).2.2.1 r p.rn p.offer.privateAt.hit t)

end Sauer.Anchors
