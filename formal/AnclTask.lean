import AnclScatterCost
import AnclScatterEdge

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
variable {D₀ : Fin 3 → Finset β} {H₀ : Finset β}
/-- The subcubic graph has now been eliminated. Only externally colored
vertices can be locked marks. The next step removes the unreleased ones. -/
structure Task (M F : Family α) (V : Finset β) (Adj : β → β → Prop)
    (row face : β → Finset α) (links : Finset β → Family α)
    (allowed : Finset β → Finset α → β → β → Prop) (demand : Finset α → Fin 3)
    (O : Fin 3 → Finset β) (buy : Fin 3 → Family α)
    (release guardRows : Family α) : Prop where
  inside : ∀ c, O c ⊆ V
  edges : ∀ c, ∀ x ∈ O c, ∀ y ∈ O c, Adj x y →
    ∃ Q, Clique V Adj Q ∧ x ∈ Q ∧ y ∈ Q ∧
      Reimburse M F Q row face (links Q) (allowed Q) (buy c) x y
  triples : ∀ c, ∀ S ∈ buy c, S.card = 3
  repaid : ∀ W ∈ release, Repaid M F W (buy (demand W)) ∧ ∃ x ∈ V,
    x ∉ Ordinary V Adj ∧ row x = W ∧ x ∉ O (demand W)
  secured : ∀ W ∈ guardRows, W ∈ M ∧ marks M F W = ∅ ∧ ∃ x ∈ V,
    row x = W ∧ ∀ c, x ∉ O c
  total : V.card + (∑ c, (buy c).card) ≤
    (∑ c, (O c).card) + release.card + guardRows.card
  once : ∀ W ∈ M, marks M F W = ∅ → 4 ≤ (V.filter fun x => row x = W).card →
    ∀ c c', (∀ x ∈ V, row x = W → x ∈ O c ∧ x ∈ O c') → c = c'

theorem Joint.scatter_task (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (h : Subcubic V Adj) (p : Proper (Ordinary V Adj) Adj f) :
    Task M F V Adj row face links allowed demand (scatter V Adj f omitAt) buy release guardRows := by
  refine ⟨j.scatter_sub f,fun _ _ i _ k => j.scatter_edge h p i k,j.triples,?_,?_,
    j.scatter_total h f,fun _ w e a _ _ t => j.scatter_once h w e a t⟩
  · intro W t
    obtain ⟨a,Q,i,x,b,r,g⟩ := j.repaid _ t
    have q := mem_cliques.mp i
    exact ⟨a,_,q.1 b,fun d => (mem_ordinary.mp d).2 _ q b,r,
      fun k => g ((j.in_color h q b).mp k)⟩
  intro W t
  obtain ⟨a,b,Q,i,x,d,r,g⟩ := j.secured _ t
  have q := mem_cliques.mp i
  exact ⟨a,b,_,q.1 d,r,fun _ k => g _ ((j.in_color h q d).mp k)⟩

end Sauer.Anchors
