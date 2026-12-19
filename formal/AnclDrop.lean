import AnclHigh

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
theorem drops (M F : Family α) (s : Panel α) (O : Fin 3 → Finset (Slot α))
    (buy : Fin 3 → Family α) : ∃ f, MarkedDrop M F s O buy f := by
  choose D r using fun U => ready_omit (Q := marks M F U) (u := veto M F s O buy U)
  let f (U) (c) := if (marks M F U).card ≤ 2 then
      (if keySlot M F U ∈ O c then marks M F U else ∅) else D U c
  have eq (U) (c) : (D U c).card = if c ∈ ready (marks M F U) (veto M F s O buy U) then 2 else 0 := by
    split
    · exact (r _ _).2.2.1 ‹_›
    rw [(r _ _).2.2.2 ‹_›,card_empty]
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro U c
    unfold f
    split
    · split
      · exact Subset.rfl
      exact empty_subset _
    exact (r _ _).1
  · intro U c
    unfold f
    split
    · split
      · assumption
      simp
    rw [eq]
    split <;> decide
  · intro U c h
    exact if_pos h
  · intro U c h
    unfold f
    rw [if_neg (by omega : ¬(marks M F U).card ≤ 2)]
    exact eq U c
  intro U c h
  unfold f
  rw [if_neg (by omega : ¬(marks M F U).card ≤ 2)]
  exact (r U c).2.1

def freeDrop (M F : Family α) (O : Fin 3 → Finset (Slot α)) (U : Finset α) (c : Fin 3) :=
  (U \ marks M F U).filter fun d => tag M F U d ∈ O c

def holes (M F : Family α) (O : Fin 3 → Finset (Slot α))
    (f : Finset α → Fin 3 → Finset α) (U : Finset α) (c : Fin 3) :=
  freeDrop M F O U c ∪ f U c

def clawback (M F : Family α) (O : Fin 3 → Finset (Slot α))
    (f : Finset α → Fin 3 → Finset α) (U : Finset α) (c : Fin 3) : ℕ :=
  if holes M F O f U c = U then 1 else 0

def rebate (M F : Family α) (s : Panel α) (O : Fin 3 → Finset (Slot α))
    (buy : Fin 3 → Family α) (U : Finset α) (c : Fin 3) : ℕ :=
  if 3 ≤ (marks M F U).card ∧ c ∈ ready (marks M F U) (veto M F s O buy U) then 1 else 0

end Sauer.Anchors
