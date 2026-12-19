import AnclTies

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products Sauer.FourUse
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {M F X Y K L C : Family α} {U T N D P H A B W S : Finset α}
variable {d e a b y z : α} {p q : Slot α} {s : Panel α} {c c' : Fin 3}
variable {V Q J : Finset (Slot α)} {Adj : Slot α → Slot α → Prop}
variable {links : Finset (Slot α) → Family α}
variable {allowed : Finset (Slot α) → Finset α → Slot α → Slot α → Prop}
variable {O : Fin 3 → Finset (Slot α)} {guardRows : Family α} {buy : Fin 3 → Family α}
variable {f : Finset α → Fin 3 → Finset α} {u : Finset α → Fin 3 → Family α}
variable {G E : Finset α} {l n : Slot α} {w : Loom α} {k : ℕ}
/-- The selected records fill each star of the complete component. -/
theorem full_star (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (v : Clique (slots M F) (Wire M F w) Q) (i : p ∈ Q) :
    ∃ pick : Slot α → Finset α, ∀ T ∈ tokens M F p, ∃ q ∈ Q, pick q = T ∧ Tie M F w T p q := by
  refine ⟨stub M F w p,?_⟩
  intro T r
  obtain ⟨q,j,h,t⟩ := Full.outlet v b ⟨m,sz,bound⟩ i r
  exact ⟨q,j,t,h⟩

theorem added_to_budget (i : T ∈ budget M F p) : T ∈ tokens M F p := budget_tokens i

end Sauer.Anchors
