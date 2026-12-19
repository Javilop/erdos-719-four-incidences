import AnclControl

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}

/-- If Z blocks, both Z and any blocking H retain the same point
of U ∩ N. Omitting that point avoids both at once. -/
theorem Anchor.joint (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (p : Offer M F U W Z H) (nw : W ≠ N) (e : U ≠ W) :
    ∃ B, Offer M F U N C B ∧ ¬Touch Z B ∧ ¬Touch H B := by
  have n4 := sz _ (m.1 h.first.flip.left.1)
  have f : ¬Touch H N := fun g => nw (p.privateAt.only _ h.first.flip.left.1 g.symm).symm
  have g : ¬Touch Z N := fun l =>
    (p.bridge.only h.first.flip.left.1 l.symm).elim h.diff.symm nw.symm
  by_cases b : Hinders N v Z
  · obtain ⟨_,a,i,j⟩ := h.roots m sz p.bridge nw e b
    have q := h.choose m sz i
    refine ⟨_,q,?_,?_⟩
    · have k := (b.retain h m sz (sz _ p.bridge.member) g p.bridge.flip.left.1
        nw p.bridge.flip.left.2).2 (mem_inter.mpr ⟨j,mem_insert_of_mem (mem_inter.mp i).2⟩)
      exact avoid_owner n4 (sz _ p.bridge.member) ⟨(mem_inter.mp i).2,h.crown.out,rfl⟩ g k
    intro l
    have m' : Hinders N v H := ⟨a,(mem_inter.mp i).2,l⟩
    have k := (m'.retain h m sz (sz _ p.privateAt.mem) f p.bridge.flip.left.1
      nw p.privateAt.hit).2 (mem_inter.mpr ⟨j,mem_insert_of_mem (mem_inter.mp i).2⟩)
    exact avoid_owner n4 (sz _ p.privateAt.mem) ⟨(mem_inter.mp i).2,h.crown.out,rfl⟩ f k l
  obtain ⟨a,j,w,k⟩ := h.free m sz (sz _ p.privateAt.mem) f
  exact ⟨_,w,fun l => b ⟨_,j,l⟩,k⟩

theorem Anchor.incompatible (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (p : Offer M F U W Z H) (nw : W ≠ N) (e : U ≠ W)
    (zc : ¬Touch C Z) (zd : ¬Touch D Z) : False := by
  have f : ¬Touch H N := fun g => nw (p.privateAt.only _ h.first.flip.left.1 g.symm).symm
  have g : ¬Touch H U := fun l => e (p.privateAt.only _ h.first.left.1 l.symm)
  have fail {C D : Finset α} {t u : α} (a : Anchor M F U N C D d t u v)
      (z : ¬Touch C Z) (b : ¬Touch C H) : False := by
    obtain ⟨B,r,q,k⟩ := a.joint m sz p nw e
    exact (r.blocks p m z (fun l => q l.symm)).elim (fun l => b l.symm) k
  exact (h.one_clear m sz (sz _ p.privateAt.mem) g f).elim
    (fail h zc) (fail h.flip zd)

end Sauer.Anchors
