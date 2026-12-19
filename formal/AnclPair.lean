import AnclAssign

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}

/-- The selected connectors of two complete components may touch.
A maximal matching leaves no contacts between live components. -/
def Meeting (links : β → Family α) (x y : β) :=
  ∃ C ∈ links x, ∃ D ∈ links y, Touch C D

variable [DecidableEq β] {links : β → Family α} {L : Finset β} {R : Finset (Finset β)}

structure Pairing (V : Finset β) (links : β → Family α)
    (R : Finset (Finset β)) : Prop where
  valid : ∀ Q ∈ R, ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ Q = {x,y} ∧ Meeting links x y
  sep : ∀ Q ∈ R, ∀ P ∈ R, Q ≠ P → Disjoint Q P

def live (V : Finset β) (R : Finset (Finset β)) := V \ R.biUnion id

theorem mem_live : x ∈ live V R ↔ x ∈ V ∧ ∀ Q ∈ R, x ∉ Q := by
  simp [live]

theorem Pairing.extend (h : Pairing V links R)
    (i : x ∈ live V R) (j : y ∈ live V R) (n : x ≠ y) (l : Meeting links x y) :
    Pairing V links (insert {x,y} R) ∧ {x,y} ∉ R := by
  obtain ⟨u,a⟩ := mem_live.mp i
  obtain ⟨v,b⟩ := mem_live.mp j
  have t (P) (p : P ∈ R) : Disjoint ({x,y} : Finset β) P := by
    refine disjoint_left.mpr ?_
    intro z g e
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl
    · exact a _ p e
    · exact b _ p e
  refine ⟨⟨?_,?_⟩,fun k => a _ k (mem_insert_self _ _)⟩
  · intro P p
    rcases mem_insert.mp p with rfl|p
    · exact ⟨_,u,_,v,n,rfl,l⟩
    exact h.valid _ p
  intro P p Q q d
  rcases mem_insert.mp p with rfl|p <;> rcases mem_insert.mp q with rfl|q
  · exact (d rfl).elim
  · exact t _ q
  · exact (t _ p).symm
  exact h.sep _ p _ q d

theorem maximal_pairs (V : Finset β) (links : β → Family α) :
    ∃ R, Pairing V links R ∧
      ∀ x ∈ live V R, ∀ y ∈ live V R, x ≠ y →
        ∀ C ∈ links x, ∀ D ∈ links y, ¬Touch C D := by
  classical
  let S := V.powerset.powerset.filter (Pairing V links)
  have ofPair (R) (p : Pairing V links R) : R ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,p⟩
    intro Q q
    obtain ⟨x,i,y,j,_,rfl,_⟩ := p.valid _ q
    exact mem_powerset.mpr (insert_subset i (singleton_subset_iff.mpr j))
  obtain ⟨R,a,m⟩ := exists_max_image S Finset.card (show S.Nonempty from
    ⟨∅,ofPair _ ⟨by simp,by simp⟩⟩)
  have p := (mem_filter.mp a).2
  refine ⟨_,p,?_⟩
  intro x i y j n C c D d g
  obtain ⟨w,z⟩ := p.extend i j n ⟨_,c,_,d,g⟩
  have := m _ (ofPair _ w)
  rw [card_insert_of_notMem z] at this
  omega

end Sauer.Anchors
