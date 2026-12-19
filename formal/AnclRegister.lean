import AnclRowVars
import AnclPairings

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
theorem key_live (i : keySlot M F U ∈ slots M F) :
    (marks M F U).Nonempty ∧ (marks M F U).card ≤ 2 := by
  rcases Sauer.FourUse.shape i with ⟨d,_,n,g⟩|⟨_,j,k⟩
  · exact (n (show d ∈ (keySlot M F U).2 from g.symm ▸ mem_singleton_self _)).elim
  exact ⟨j,k⟩

theorem at_most (_w : U ∈ M) (sz : U.card = 4) :
    (rowVars (slots M F) U).card ≤
      4 - (marks M F U).card + if keySlot M F U ∈ slots M F then 1 else 0 := by
  have b := row_le (Subset.rfl : slots M F ⊆ slots M F) U
  have d := card_filter_le (U \ marks M F U) (fun d => tag M F U d ∈ slots M F)
  rw [card_sdiff_of_subset mark_sub,sz] at d
  exact b.trans (Nat.add_le_add_right d _)

def banned (M F : Family α) (s : Panel α) (O : Fin 3 → Finset (Slot α))
    (buy : Fin 3 → Family α) (U : Finset α) (c : Fin 3) : Family α :=
  (roster M F s U).filter fun T => (s T).1 ∈ O c ∧ ¬Pays (buy c) T

theorem mem_banned : T ∈ banned M F s O buy U c ↔
    T ∈ roster M F s U ∧ (s T).1 ∈ O c ∧ ¬Pays (buy c) T := mem_filter

def veto (M F : Family α) (s : Panel α) (O : Fin 3 → Finset (Slot α))
    (buy : Fin 3 → Family α) (U : Finset α) (d : α) (c : Fin 3) : Prop :=
  ∃ T ∈ banned M F s O buy U c, (s T).2.2 = {d}

/-- The exact record checks needed after scheduling. At four marks a
paid contact is not a forbidden occurrence. -/
structure Register (M F : Family α) (s : Panel α) (O : Fin 3 → Finset (Slot α))
    (buy : Fin 3 → Family α) : Prop where
  direct : ∀ T ∈ overlap F M, ∀ c, (s T).1 ∈ O c → (s T).2 ∈ O c → Pays (buy c) T
  group : ∀ U ∈ M, (marks M F U).card = 2 → ∀ c, ∃ d ∈ U, tag M F U d ∉ O c
  low : ∀ U ∈ M, (marks M F U).card = 3 → ∀ T ∈ roster M F s U, ∀ c c',
    (s T).1 ∈ O c → (s T).1 ∈ O c' → c = c'
  high : ∀ U ∈ M, (marks M F U).card = 4 → ∀ c, (banned M F s O buy U c).card ≤ 2

end Sauer.Anchors
