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
theorem Joint.scatter_edge (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (h : Subcubic V Adj)
    (p : Proper (Ordinary V Adj) Adj f) (i : x ∈ scatter V Adj f omitAt c)
    (t : y ∈ scatter V Adj f omitAt c) (a : Adj x y) :
    ∃ Q, Clique V Adj Q ∧ x ∈ Q ∧ y ∈ Q ∧
      Reimburse M F Q row face (links Q) (allowed Q) (buy c) x y := by
  have b := j.scatter_sub f c i
  have d := j.scatter_sub f c t
  have e : ∃ Q, Clique V Adj Q ∧ x ∈ Q := by
    by_contra! n
    have r := mem_ordinary.mpr ⟨b,n⟩
    have s : y ∈ Ordinary V Adj := by
      refine mem_ordinary.mpr ⟨d,fun Q q v => ?_⟩
      exact n Q q (q.closed h v b (h.symm _ b _ d a))
    exact p _ r _ s a (((j.out_color r).mp i).trans ((j.out_color s).mp t).symm)
  obtain ⟨Q,q,k⟩ := e
  have g := q.closed h k d a
  exact ⟨_,q,k,g,j.double _ (mem_cliques.mpr q) _ _ ((j.in_color h q k).mp i) _
    ((j.in_color h q g).mp t) (fun d => h.irrefl _ b (d ▸ a))⟩

theorem Joint.scatter_once (j : Joint M F (cliques V Adj) id row face links allowed demand omitAt buy release guardRows) (h : Subcubic V Adj)
    (w : W ∈ M) (e : marks M F W = ∅)
    (a : 4 ≤ (V.filter fun x => row x = W).card)
    (t : ∀ x ∈ V, row x = W → x ∈ scatter V Adj f omitAt c ∧
      x ∈ scatter V Adj f omitAt c') : c = c' := by
  by_contra n
  apply n
  refine j.once _ w e _ a (fun _ i => (mem_filter.mp i).2) ?_ c c' ?_
  · intro x i
    obtain ⟨k,v⟩ := mem_filter.mp i
    obtain ⟨a,b⟩ := t _ k v
    rcases mem_scatter.mp a with ⟨l,r⟩|⟨Q,q,g⟩
    · exact (n (r.symm.trans ((j.out_color l).mp b))).elim
    exact ⟨_,mem_cliques.mpr q,j.inside _ (mem_cliques.mpr q) _ g⟩
  intro Q i x k v
  have q := mem_cliques.mp i
  obtain ⟨a,b⟩ := t _ (q.1 k) v
  exact ⟨(j.in_color h q k).mp a,(j.in_color h q k).mp b⟩

end Sauer.Anchors
