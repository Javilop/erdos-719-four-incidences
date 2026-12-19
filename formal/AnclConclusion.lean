import AnclExtended
import MulPattern

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Products Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {w : Loom α}
/-- The order-of-records check from Section 5 supplies the
last input of the third-contact argument. -/
theorem repeats_at_minimum (a : Bounds M F) (b : Sound M F w) (z : Best M F w)
    (Q : Finset (Slot α)) (g : Full M F w Q) : Repeats M F w Q :=
  fun _ i _ j _ _ _ e => g.pattern z b a i j e

/-- All three covers with their total cost in Section 20. -/
theorem mixed_three (a : Bounds M F) :
    ∃ X : Fin 3 → Family α, (∀ c, Uniform 3 (X c) ∧ Covers F (X c)) ∧
      (∑ c, (X c).card) ≤ 9 * M.card :=
  three_of_repeats a fun _ b z => repeats_at_minimum a b z

/-- Theorem 1 with the internal representation of marks. -/
theorem mixed_bound (a : Bounds M F) : Desired F M 3 :=
  cover_of_repeats a fun _ b z => repeats_at_minimum a b z

/-- Section 20 for any partition into mutually avoiding parts. -/
theorem erdos_719_mixed (n : ℕ) (H : Family (Fin n))
    (p : ByParts (simplices H 3)) (h : H.IsUniform 3) :
    ∃ D : Family (Fin n), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=
  erdos_719_of_local n H p h fun _ _ => mixed_bound

end Sauer.Anchors
