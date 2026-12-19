import OrTip

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}

/-- The four positions of a complete component. Each is an unmarked
face at a row with at most one mark. -/
structure Positions (M F : Family α) (row face : β → Finset α) (Q : Finset β) : Prop where
  size : Q.card = 4
  member : ∀ x ∈ Q, row x ∈ M
  short : ∀ x ∈ Q, (marks M F (row x)).card ≤ 1
  fresh : ∀ x ∈ Q, ∃ d ∈ row x, d ∉ marks M F (row x) ∧ face x = (row x).erase d
  distinct : Set.InjOn row Q

/-- A connector has no other contacts in the fixed packing. -/
structure Connector (M F : Family α) (U N C : Finset α) : Prop where
  member : C ∈ F
  outside : C ∉ M
  exactRows : contacts M C = {U,N}

/-- The ordinary case in Section 6. The four faces determine
the connectors. -/
structure Direct (M F : Family α) (row face : β → Finset α) (Q : Finset β)
    : Prop extends Positions M F row face Q where
  link : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
    Connector M F (row x) (row y) (face x ∪ face y)

/-- The repeated variable x in an auxiliary component, its recipient
N and the two contacts C and D. -/
structure Auxiliary (M F : Family α) (row face : β → Finset α) (Q : Finset β)
    (x : β) (N C D : Finset α) : Prop extends Positions M F row face Q where
  here : x ∈ Q
  recipient : N ∈ M
  four : (marks M F N).card = 4
  different : C ≠ D
  first : Connector M F (row x) N C
  second : Connector M F (row x) N D
  atFirst : face x ⊆ C
  atSecond : face x ⊆ D

end Sauer.Anchors
