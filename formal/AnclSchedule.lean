import AnclStrategy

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
variable {skip : Finset β} {l₀ : Finset α}
/-- The subcubic scheduling lemma. No coloring, decomposition into K4s,
selection of pair weights, Hall representative, or omission choices are
required as input. -/
theorem strategy [Nonempty β] (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : Subcubic V Adj) (s : ∀ Q, Clique V Adj Q → LiveEntry M F row face Q (links Q))
    (k : OnePattern M F (cliques V Adj) id row face links)
    (a : Authorized (cliques V Adj) id links allowed)
    (l : Locks M F V Adj row lock key) :
    ∃ O buy guardRows, Strategy M F V Adj row face links allowed lock O buy guardRows := by
  obtain ⟨f,p⟩ := outside h
  obtain ⟨omitAt,buy,release,guardRows,j⟩ := joint_solution m sz
    (fun Q i => s Q (mem_cliques.mp i)) k a (fun W => f (key W))
  exact ⟨_,_,_,(j.scatter_task h p).schedule l (fun _ i _ => j.out_color i)⟩

omit [DecidableEq β] in
theorem Strategy.off_pair (s : Strategy M F V Adj row face links allowed lock O buy guardRows)
    (i : x ∈ Ordinary V Adj) (k : x ∈ O c) (l : y ∈ O c) (d : Adj x y) : False := by
  obtain ⟨Q,q,f,_,_⟩ := s.edges _ _ k _ l d
  exact (mem_ordinary.mp i).2 _ q f

omit [DecidableEq β] in
theorem Strategy.record (s : Strategy M F V Adj row face links allowed lock O buy guardRows)
    (i : x ∈ Ordinary V Adj) (d : x ∈ O c) (e : x ∈ O c') : c = c' :=
  s.outside _ i _ _ d e

omit [DecidableEq β] in
theorem Repaid.purchased (t : Repaid M F W X) (k : Private M F W P) :
    ∃ S ∈ X, S ⊆ P := by
  obtain ⟨_,_,T,_,g,r⟩ := t
  exact (g P k).symm ▸ r

end Sauer.Anchors
