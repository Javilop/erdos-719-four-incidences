import AnclScatter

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
theorem Subcubic.ordinary_count (h : Subcubic V Adj) :
    (Ordinary V Adj).card + 4 * (cliques V Adj).card = V.card := by
  have sep : Disjoint (Ordinary V Adj) ((cliques V Adj).biUnion id) := by
    refine disjoint_left.mpr ?_
    intro x i k
    obtain ⟨Q,t,l⟩ := mem_biUnion.mp k
    exact (mem_ordinary.mp i).2 _ (mem_cliques.mp t) l
  have dis : Set.PairwiseDisjoint (↑(cliques V Adj) : Set (Finset β)) id := by
    intro Q q Y y n
    exact (mem_cliques.mp q).disjoint (mem_cliques.mp y) h n
  have count : (∑ Q ∈ cliques V Adj, (id Q).card) = 4 * (cliques V Adj).card := by
    rw [sum_congr (rfl : cliques V Adj = cliques V Adj)
      (show ∀ Q ∈ cliques V Adj, (id Q).card = 4 from fun _ i => (mem_cliques.mp i).2.1)]
    simp [Nat.mul_comm]
  have r := congrArg card (Ordinary.union_cliques (V := V) (Adj := Adj))
  rw [card_union_of_disjoint sep,card_biUnion dis,count] at r
  exact r

theorem Joint.scatter_count (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (h : Subcubic V Adj) (f : β → Fin 3)
    (c : Fin 3) : (scatter V Adj f omitAt c).card =
      ((Ordinary V Adj).filter fun x => f x = c).card +
      ∑ Q ∈ cliques V Adj, (omitAt Q c).card := by
  have sep : Disjoint ((Ordinary V Adj).filter fun x => f x = c)
      ((cliques V Adj).biUnion fun Q => omitAt Q c) := by
    refine disjoint_left.mpr ?_
    intro x i k
    obtain ⟨Q,t,l⟩ := mem_biUnion.mp k
    exact (mem_ordinary.mp (mem_filter.mp i).1).2 _ (mem_cliques.mp t) (j.inside _ t _ l)
  have dis : Set.PairwiseDisjoint (↑(cliques V Adj) : Set (Finset β)) (fun Q => omitAt Q c) := by
    intro Q q Y y n
    exact ((mem_cliques.mp q).disjoint (mem_cliques.mp y) h n).mono
      (j.inside _ q _) (j.inside _ y _)
  unfold scatter
  rw [card_union_of_disjoint sep,card_biUnion dis]

theorem Joint.scatter_total (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (h : Subcubic V Adj) (f : β → Fin 3) :
    V.card + (∑ c, (buy c).card) ≤
      (∑ c, (scatter V Adj f omitAt c).card) + release.card + guardRows.card := by
  simp_rw [j.scatter_count h f]
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr
    (fun _ _ => mem_univ _),sum_comm (s := (univ : Finset (Fin 3))) (t := cliques V Adj)]
  have := h.ordinary_count
  have := j.total
  omega

end Sauer.Anchors
