import AnclTraceEnd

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
variable {J : Finset α} {d' t' u' v' : α}

/-- Two auxiliary sources, one at each endpoint of an ordinary bridge.
All indicated connectors from distinct components are mutually avoiding. -/
structure Twins (M F : Family α) (U N C D W R J K Z : Finset α) : Prop where
  link : Connector M F U W Z
  wn : W ≠ N
  uw : U ≠ W
  rn : R ≠ N
  ru : R ≠ U
  left : ∀ X ∈ ({C,D} : Family α), ¬Touch Z X
  right : ∀ Y ∈ ({J,K} : Family α), ¬Touch Z Y
  cross : Apart {C,D} {J,K}

theorem Twins.flip (p : Twins M F U N C D W R J K Z) :
    Twins M F W R J K U N C D Z :=
  ⟨p.link.flip,p.ru.symm,p.uw.symm,p.rn.symm,p.wn.symm,p.right,p.left,p.cross.symm⟩

theorem Twins.fork (p : Twins M F U N C D W R J K Z)
    (b : Anchor M F W R J K d' t' u' v')
    (i : Y ∈ ({J,K} : Family α)) (q : Offer M F W R Y H)
    (z : ¬Touch Z H) : Fork M F U N C D W R Z Y H :=
  ⟨p.link,q,p.wn,p.uw,p.rn,p.ru,b.diff.symm,
    fun k => p.left _ (by simp) k.symm,fun k => p.left _ (by simp) k.symm,
    p.cross _ (by simp) _ i,p.cross _ (by simp) _ i,p.right _ i,z⟩

theorem Twins.pick (p : Twins M F U N C D W R J K Z)
    (b : Anchor M F W R J K d' t' u' v')
    (m : MaximalSize F M) (sz : Uniform 4 F) (i : a ∈ W ∩ R) :
    Fork M F U N C D W R Z J (insert v' (R.erase a)) := by
  apply p.fork b (by simp) (b.choose m sz i)
  apply b.protect m sz (sz _ p.link.member) _ p.link.flip.left.1 b.diff p.link.flip.left.2 i
  exact fun g => (p.link.only b.first.flip.left.1 g.symm).elim p.ru b.diff.symm

theorem Twins.no_block (p : Twins M F U N C D W R J K Z)
    (h : Anchor M F U N C D d t u v) (b : Anchor M F W R J K d' t' u' v')
    (m : MaximalSize F M) (sz : Uniform 4 F) : ¬Hinders N v Z := by
  intro z
  have vw := (h.roots m sz p.link p.wn p.uw z).1
  have ne : v ≠ v' := fun k => b.far m sz (k ▸ vw)
  have old (a) (i : a ∈ W ∩ R) : v ∈ R.erase a := by
    have q := (p.pick b m sz i).bounds h m sz
    exact (mem_insert.mp q.2.2.2.1).resolve_left ne
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (W ∩ R).card by rw [(b.enter m sz).2.2];decide)
  have vr := mem_of_mem_erase (old _ i)
  exact notMem_erase _ _ (old v (mem_inter.mpr ⟨vw,vr⟩))

theorem Anchor.any (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (i : a ∈ N) :
    ∃ Y ∈ ({C,D} : Family α), Offer M F U N Y (insert v (N.erase a)) := by
  by_cases e : a ∈ U
  · exact ⟨C,by simp,h.choose m sz (mem_inter.mpr ⟨e,i⟩)⟩
  have g : a ∈ N \ U := mem_sdiff.mpr ⟨i,e⟩
  rw [h.rest m sz,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl
  · exact ⟨C,by simp,h.option_at m sz (mem_inter.mpr ⟨h.atC.fresh,i⟩)⟩
  exact ⟨D,by simp,h.flip.option_at m sz (mem_inter.mpr ⟨h.atD.fresh,i⟩)⟩

/-- With both bridges clean the opposite support contains v. The
option omitting v is now available, contradicting the forced trace. -/
theorem Twins.impossible (p : Twins M F U N C D W R J K Z)
    (h : Anchor M F U N C D d t u v) (b : Anchor M F W R J K d' t' u' v')
    (m : MaximalSize F M) (sz : Uniform 4 F) : False := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (W ∩ R).card by rw [(b.enter m sz).2.2];decide)
  have k := (p.pick b m sz i).bounds h m sz
  have vr := k.2.2.2.2.2 (p.no_block h b m sz)
  obtain ⟨Y,j,q⟩ := b.any m sz vr
  have z : ¬Touch Z (insert v' (R.erase v)) :=
    fun l => p.flip.no_block b h m sz ⟨v,vr,l⟩
  have g := (p.fork b j q z).bounds h m sz
  have ne : v ≠ v' := fun e => b.crown.out (e ▸ vr)
  exact notMem_erase _ _ ((mem_insert.mp g.2.2.2.1).resolve_left ne)

end Sauer.Anchors
