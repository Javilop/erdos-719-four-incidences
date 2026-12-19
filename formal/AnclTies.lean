import AnclWire
import MulDegree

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
theorem tie_not_self (b : Sound M F w) (i : Tie M F w T p q) : p ≠ q :=
  i.different b

theorem wire_subcubic (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) :
    Subcubic (slots M F) (Wire M F w) := b.degree ⟨m,sz,bound⟩

theorem no_duplicate (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) (v : Clique (slots M F) (Wire M F w) Q) (i : p ∈ Q)
    (e : Tie M F w T p q) (e' : Tie M F w P p q) : T = P :=
  Full.no_double v b ⟨m,sz,bound⟩ i e e'

end Sauer.Anchors
