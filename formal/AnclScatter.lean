import AnclAmalgam
import AnclClique
import AnclBrooks

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {M F X : Family α} {U T N D P H A B C W S : Finset α}
variable {row face : β → Finset α} {V Q Y lock : Finset β} {x y z : β} {Adj : β → β → Prop}
variable {links : Finset β → Family α} {allowed : Finset β → Finset α → β → β → Prop}
variable {demand : Finset α → Fin 3} {f : β → Fin 3} {key : Finset α → β}
variable {omitAt : Finset β → Fin 3 → Finset β} {O : Fin 3 → Finset β}
variable {release guardRows : Family α} {buy : Fin 3 → Family α} {c c' : Fin 3}
/-- The noncomplete components are colored separately. Their omissions are
then combined with those already chosen within complete components. -/
def scatter (V : Finset β) (Adj : β → β → Prop) (f : β → Fin 3)
    (omitAt : Finset β → Fin 3 → Finset β) (c : Fin 3) : Finset β :=
  ((Ordinary V Adj).filter fun x => f x = c) ∪
    (cliques V Adj).biUnion fun Q => omitAt Q c

theorem mem_scatter : x ∈ scatter V Adj f omitAt c ↔
    (x ∈ Ordinary V Adj ∧ f x = c) ∨ ∃ Q, Clique V Adj Q ∧ x ∈ omitAt Q c := by
  simp only [scatter,mem_union,mem_filter,mem_biUnion,mem_cliques]

theorem Joint.scatter_sub (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (f : β → Fin 3) (c : Fin 3) :
    scatter V Adj f omitAt c ⊆ V := by
  intro x i
  rcases mem_scatter.mp i with ⟨l,_⟩|⟨Q,t,k⟩
  · exact (mem_ordinary.mp l).1
  exact t.1 (j.inside _ (mem_cliques.mpr t) c k)

theorem Joint.out_color (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (l : x ∈ Ordinary V Adj) :
    x ∈ scatter V Adj f omitAt c ↔ f x = c := by
  refine ⟨?_,fun a => mem_scatter.mpr (.inl ⟨l,a⟩)⟩
  intro i
  rcases mem_scatter.mp i with ⟨_,e⟩|⟨Q,t,k⟩
  · exact e
  exact ((mem_ordinary.mp l).2 _ t (j.inside _ (mem_cliques.mpr t) c k)).elim

theorem Joint.in_color (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (h : Subcubic V Adj) (q : Clique V Adj Q)
    (l : x ∈ Q) : x ∈ scatter V Adj f omitAt c ↔ x ∈ omitAt Q c := by
  refine ⟨?_,fun a => mem_scatter.mpr (.inr ⟨_,q,a⟩)⟩
  intro i
  rcases mem_scatter.mp i with ⟨d,_⟩|⟨Y,t,k⟩
  · exact ((mem_ordinary.mp d).2 _ q l).elim
  have g : Q = Y := q.unique t h l (j.inside _ (mem_cliques.mpr t) c k)
  exact g.symm ▸ k

end Sauer.Anchors
