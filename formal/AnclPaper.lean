import AnclConditional
import AnclBundle
import AnclRedirect
import MulBest

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Products Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {w : Loom α}
/-- The remaining local assertion only concerns a choice of records
minimizing the number of four-cliques. -/
theorem local_of_clean (a : Bounds M F)
    (r : ∀ w : Loom α, Sound M F w → Best M F w →
      ∀ Q, Full M F w Q → CleanEntry M F w Q) : Desired F M 3 := by
  obtain ⟨w,b,z⟩ := a.best
  exact clean_cover a b (r w b z)

/-- The application of Sections 6–20 to #719, taking the local
redirection at the start of Section 6 as input. -/
theorem ByParts.conditional_bound (n : ℕ) (H : Family (Fin n))
    (p : ByParts (simplices H 3)) (h : H.IsUniform 3)
    (r : ∀ M F : Family (Fin n), Bounds M F →
      ∀ w, Sound M F w → Best M F w →
      ∀ Q, Full M F w Q → CleanEntry M F w Q) :
    ∃ D : Family (Fin n), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) :=
  erdos_719_of_local n H p h fun _ _ a => local_of_clean a (r _ _ a)

end Sauer.Anchors
