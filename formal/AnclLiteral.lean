import AnclPaths
import AnclConclusion

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {α : Type*} [DecidableEq α]
variable {M F N : Family α} {U T P W S : Finset α} {d e : α}
/-- Theorem 1 written using distinct common triples and the actual
number of members containing every such triple. -/
theorem four_incidence_literal (s : ∀ U ∈ F, U.card = 4)
    (m : Largest F M)
    (b : ∀ U ∈ M, ∀ T : Finset α, T.card = 3 → T ⊆ U →
      (F.filter fun V => T ⊆ V).card ≤ if (markedFaces F M U).card ≤ 1 then 4 else 3) :
    ∃ C : Family α, (∀ T ∈ C, T.card = 3) ∧
      (∀ U ∈ F, ∃ T ∈ C, T ⊆ U) ∧ C.card ≤ 3 * M.card :=
  mixed_bound (literal_bounds.mpr ⟨s,m,b⟩)

/-- The corollary with connected components defined by paths
of shared triples in the actual family of tetrahedra. -/
theorem erdos_719_component_test (n : ℕ) (H : Family (Fin n))
    (p : ComponentTest (simplices H 3)) (h : H.IsUniform 3) :
    ∃ D : Family (Fin n), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=
  erdos_719_mixed n H (p.by_parts (fun _ i => (simplex.mp i).1)) h

end Sauer.Anchors
