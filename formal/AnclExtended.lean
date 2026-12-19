import AnclNearFinal

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Products Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {w : Loom α}
/-- Three covers whose total cost is at most nine per row.
The condition on repeated senders only applies to a minimum. -/
theorem three_of_repeats (a : Bounds M F)
    (h : ∀ w, Sound M F w → Best M F w → ∀ Q, Full M F w Q → Repeats M F w Q) :
    ∃ X : Fin 3 → Family α, (∀ c, Uniform 3 (X c) ∧ Covers F (X c)) ∧
      (∑ c, (X c).card) ≤ 9 * M.card := by
  obtain ⟨w,b,z⟩ := a.best
  refine wired_covers b a.maximum a.uniform a.bound ?_
  intro Q g
  have r := completes_page a b z g (h w b z Q g)
  exact entry_of_shape b a.maximum a.uniform a.bound g (r.shape a b g)

theorem ByParts.from_repeats (n : ℕ) (H : Family (Fin n))
    (p : ByParts (simplices H 3)) (h : H.IsUniform 3)
    (r : ∀ M F : Family (Fin n), Bounds M F →
      ∀ w, Sound M F w → Best M F w →
      ∀ Q, Full M F w Q → Repeats M F w Q) :
    ∃ D : Family (Fin n), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) :=
  erdos_719_of_local n H p h fun _ _ a => cover_of_repeats a (r _ _ a)

end Sauer.Anchors
