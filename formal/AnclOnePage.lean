import AnclReadoutEnd

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products Sauer.FourUse
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {M F X Y K L C : Family α} {U T N D P H A B W S : Finset α}
variable {d e a b y z : α} {p q : Slot α} {s : Panel α} {c c' : Fin 3}
variable {V Q J : Finset (Slot α)} {Adj : Slot α → Slot α → Prop}
variable {links : Finset (Slot α) → Family α}
variable {allowed : Finset (Slot α) → Finset α → Slot α → Slot α → Prop}
variable {O : Fin 3 → Finset (Slot α)} {guardRows : Family α} {buy : Fin 3 → Family α}
variable {f : Finset α → Fin 3 → Finset α} {u : Finset α → Fin 3 → Family α}
variable {G E : Finset α} {l n : Slot α} {w : Loom α} {k : ℕ}
def pageUse (M F : Family α) (w : Loom α) (N : Finset α) (Q : Finset (Slot α)) :=
  (page M F w.s N).filter fun T => send w.s T ∈ Q

theorem on_use : T ∈ pageUse M F w N Q ↔ T ∈ page M F w.s N ∧ send w.s T ∈ Q := mem_filter

theorem use_size (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : Auxiliary M F atRow faceOf Q p N T P)
    (i : T ∈ listed M F w Q) (j : P ∈ listed M F w Q) :
    3 ≤ (pageUse M F w N Q).card := by
  obtain ⟨q,d,G,f⟩ := read_aux b m sz h.toPositions h.here i h.first.exactRows h.four
  obtain ⟨_,_,_,g⟩ := read_aux b m sz h.toPositions h.here j h.second.exactRows h.four
  obtain ⟨o,a,n⟩ := trail_page b f
  have t : T ∈ pageUse M F w N Q := on_use.mpr ⟨o,f.2.1 ▸ h.here⟩
  have y : P ∈ pageUse M F w N Q :=
    on_use.mpr ⟨(trail_page b g).1,g.2.1 ▸ h.here⟩
  have x : G ∈ pageUse M F w N Q := on_use.mpr ⟨a,f.2.2 ▸ d⟩
  have sub : ({T,P,G} : Family α) ⊆ pageUse M F w N Q :=
    insert_subset t (insert_subset y (singleton_subset_iff.mpr x))
  have s : T ≠ G := fun e => n (f.2.1.trans ((congrArg (send w.s) e).trans f.2.2.symm))
  have z : P ≠ G := fun e => n (g.2.1.trans ((congrArg (send w.s) e).trans f.2.2.symm))
  exact (card_eq_three.mpr ⟨_,_,_,h.different,s,z,rfl⟩).ge.trans (card_le_card sub)

theorem one_page (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) : OnePattern M F (cliques (slots M F) (Wire M F w)) id atRow faceOf (listed M F w) := by
  intro Q v J y n N i j
  obtain ⟨x,T,g,P,h,t⟩ := i
  obtain ⟨l,G,e,E,a,r⟩ := j
  have d := use_size b m sz t g h
  have f := use_size b m sz r e a
  have sep := (mem_cliques.mp v).disjoint (mem_cliques.mp y) (wire_subcubic b m sz bound) n
  have dis : Disjoint (pageUse M F w N Q) (pageUse M F w N J) :=
    disjoint_left.mpr fun _ l q => disjoint_left.mp sep (on_use.mp l).2 (on_use.mp q).2
  have sub : pageUse M F w N Q ∪ pageUse M F w N J ⊆ page M F w.s N :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have z := (card_le_card sub).trans (page_size b.panel m sz bound N)
  rw [card_union_of_disjoint dis] at z
  change 3 ≤ (pageUse M F w N Q).card at d
  change 3 ≤ (pageUse M F w N J).card at f
  omega

end Sauer.Anchors
