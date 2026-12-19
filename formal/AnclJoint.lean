import AnclRep

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
open Sauer.Products
variable {S : Finset α}
variable {ι : Type*} {L K T₀ : Finset ι} {slots : ι → Finset β} {links : ι → Family α}
variable {chosen : ι → β} {common target : ι → Finset α} {u v t₀ r₀ : ι}
variable {S₁ : Finset α}
variable {x₀ y₀ : ι → β} {origin : ι → ι}
variable {job : ι → Job} {keep : ι → β}
variable {kind : Job} {r' : ι → Finset α}
variable {U' : Finset α}
open scoped Classical
variable {demand : Finset α → Fin 3} {C₀ P₀ H₀ : Finset ι}
variable {W : Finset α} {O : Fin 3 → Finset β} {R₀ : Family α}
variable {buy : Fin 3 → Family α} {direct : Prop} {count : ℕ} {c c' : Fin 3}
variable {F₀ : Finset α}
variable {omitAt : ι → Fin 3 → Finset β} {release guardRows : Family α}
variable {R : Finset (Finset ι)} {J J' : Finset ι}
variable {duo : ι → Finset β} {allowed : ι → Finset α → β → β → Prop}
variable {ends : Finset ι → Finset β} {rare : Finset ι → Fin 3} {a₀ : Finset ι → Finset α}
variable {colour : ι → Fin 3} {fixed : ι → Finset α} {Y : Finset β}
variable {dropOne : ι → β} {rv : ι → Finset β} {z₁ : Finset α}
variable {payAt : Fin 3 → Family α} {outAt : ι → Fin 3 → Finset β}
/-- In a live component, a double omission uses the actual union of
the two triples. In a paired component, it uses an authorized connector.
A proof of reimbursement contains its purchased triple. -/
def Reimburse (M F : Family α) (Q : Finset β) (row face : β → Finset α)
    (X : Family α) (allow : Finset α → β → β → Prop) (Y : Family α) (x y : β) : Prop :=
  (Direct M F row face Q ∧ Present Q face X ∧ ∃ S ∈ Y, S ⊆ face x ∪ face y) ∨
    (∃ C ∈ X, (∃ S ∈ Y, S ⊆ C) ∧ (allow C x y ∨ allow C y x))

structure Joint (M F : Family α) (K : Finset ι) (slots : ι → Finset β)
    (row face : β → Finset α) (links : ι → Family α)
    (allowed : ι → Finset α → β → β → Prop) (demand : Finset α → Fin 3)
    (omitAt : ι → Fin 3 → Finset β) (buy : Fin 3 → Family α)
    (release guardRows : Family α) : Prop where
  inside : ∀ u ∈ K, ∀ c, omitAt u c ⊆ slots u
  double : ∀ u ∈ K, ∀ c, ∀ x ∈ omitAt u c, ∀ y ∈ omitAt u c, x ≠ y →
    Reimburse M F (slots u) row face (links u) (allowed u) (buy c) x y
  triples : ∀ c, ∀ S ∈ buy c, S.card = 3
  repaid : ∀ W ∈ release, Repaid M F W (buy (demand W)) ∧ ∃ u ∈ K, ∃ x ∈ slots u,
    row x = W ∧ x ∉ omitAt u (demand W)
  secured : ∀ W ∈ guardRows, W ∈ M ∧ marks M F W = ∅ ∧ ∃ u ∈ K, ∃ x ∈ slots u,
    row x = W ∧ ∀ c, x ∉ omitAt u c
  total : 4 * K.card + (∑ c, (buy c).card) ≤
    (∑ u ∈ K, ∑ c, (omitAt u c).card) + release.card + guardRows.card
  once : ∀ W ∈ M, marks M F W = ∅ → ∀ Y : Finset β, 4 ≤ Y.card →
    (∀ x ∈ Y, row x = W) → (∀ x ∈ Y, ∃ u ∈ K, x ∈ slots u) → ∀ c c',
    (∀ u ∈ K, ∀ x ∈ slots u, row x = W → x ∈ omitAt u c ∧ x ∈ omitAt u c') → c = c'

abbrev Tandem.joinOmit (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (omitAt : ι → Fin 3 → Finset β)
    (u : ι) (c : Fin 3) : Finset β :=
  if u ∈ R.biUnion id then p.withdraw u c else omitAt u c

abbrev Tandem.joinBuy (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (buy : Fin 3 → Family α)
    (c : Fin 3) : Family α := buy c ∪ p.pay c

theorem Tandem.untouched (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (l : u ∈ live K R) (c : Fin 3) :
    p.joinOmit omitAt u c = omitAt u c := if_neg (mem_sdiff.mp l).2

theorem Tandem.used (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (l : u ∈ R.biUnion id) (c : Fin 3) :
    p.joinOmit omitAt u c = p.withdraw u c := if_pos l

end Sauer.Anchors
