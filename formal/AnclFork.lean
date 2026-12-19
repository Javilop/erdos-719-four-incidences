import AnclExclude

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

/-- An ordinary connector Z joins the anchor row U to the root W
of a second exchange (Y,H). The supporting rows are N and R. -/
structure Fork (M F : Family α) (U N C D W R Z Y H : Finset α) : Prop where
  link : Connector M F U W Z
  offer : Offer M F W R Y H
  hn : W ≠ N
  hu : U ≠ W
  rn : R ≠ N
  ru : R ≠ U
  rw : R ≠ W
  cz : ¬Touch C Z
  dz : ¬Touch D Z
  cy : ¬Touch C Y
  dy : ¬Touch D Y
  zy : ¬Touch Z Y
  zh : ¬Touch Z H

theorem Fork.flip (p : Fork M F U N C D W R Z Y H) :
    Fork M F U N D C W R Z Y H :=
  ⟨p.link,p.offer,p.hn,p.hu,p.rn,p.ru,p.rw,p.dz,p.cz,p.dy,p.cy,p.zy,p.zh⟩

theorem Fork.away (p : Fork M F U N C D W R Z Y H) (h : Anchor M F U N C D d t u v) :
    ¬Touch Z N ∧ ¬Touch Y N ∧ ¬Touch H N ∧ ¬Touch H U := by
  have n := h.first.flip.left.1
  exact ⟨fun g => (p.link.only n g.symm).elim h.diff.symm p.hn.symm,
    fun g => (p.offer.bridge.only n g.symm).elim p.hn.symm p.rn.symm,
    fun g => p.rn (p.offer.privateAt.only _ n g.symm).symm,
    fun g => p.ru (p.offer.privateAt.only _ p.link.left.1 g.symm).symm⟩

theorem Fork.stop (p : Fork M F U N C D W R Z Y H)
    (m : MaximalSize F M) (choice : Offer M F U N C P)
    (g : ¬Touch C H) (z : ¬Touch Z P) (y : ¬Touch Y P) (b : ¬Touch H P) : False := by
  apply choice.chain p.offer p.link m (fun l => p.cz l.symm) z p.zy p.zh
  intro X i T j
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact p.cy
  · exact g
  · exact fun a => y a.symm
  exact fun a => b a.symm

theorem Fork.clear (p : Fork M F U N C D W R Z Y H) (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) : ¬Touch C H ∨ ¬Touch D H :=
  h.one_clear m sz (sz _ p.offer.privateAt.mem) (p.away h).2.2.2 (p.away h).2.2.1

theorem Fork.excluded (p : Fork M F U N C D W R Z Y H) (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) (i : a ∈ U ∩ N)
    (y : ¬Touch Y (insert v (N.erase a))) (b : ¬Touch H (insert v (N.erase a))) :
    False := by
  have z : ¬Touch Z (insert v (N.erase a)) := by
    intro l
    have e : Hinders N v Z := ⟨a,(mem_inter.mp i).2,l⟩
    have k := (e.retain h m sz (sz _ p.link.member) (p.away h).1 p.link.left.1
      h.diff p.link.left.2).2 (mem_inter.mpr ⟨(mem_inter.mp i).1,
        mem_insert_of_mem (mem_inter.mp i).2⟩)
    exact avoid_owner (sz _ (m.1 h.first.flip.left.1)) (sz _ p.link.member)
      ⟨(mem_inter.mp i).2,h.crown.out,rfl⟩ (p.away h).1 k l
  exact (p.clear h m sz).elim (fun l => p.stop m (h.choose m sz i) l z y b)
    (fun l => p.flip.stop m (h.flip.choose m sz i) l z y b)

end Sauer.Anchors
