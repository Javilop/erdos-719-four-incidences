import AnclHigher

set_option autoImplicit false
namespace Sauer.Anchors

/-- Literal conclusion and quantifiers of #719, conditioned only on
    the recursion through links and mixed incidence components. -/
theorem erdos_719_restricted :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      LinkTree r (simplices H r) →
      H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r _ n H q h
  exact erdos_719_incidence_tree h q

end Sauer.Anchors
