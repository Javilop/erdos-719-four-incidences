import AnclPayments
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- Good colours on a row are those in which two of the marked
faces can be omitted. -/
def refused (Q : Finset β) (u : β → Fin 3 → Prop) (c : Fin 3) : Finset β := by
  classical
  exact Q.filter fun x => u x c

def ready (Q : Finset β) (refuse : β → Fin 3 → Prop) : Finset (Fin 3) := by
  classical
  exact univ.filter fun c => (Q \ refused Q refuse c).card ≥ 2

theorem mem_refused {u : β → Fin 3 → Prop} {c : Fin 3} :
    x ∈ refused Q u c ↔ x ∈ Q ∧ u x c := by
  classical
  exact mem_filter

theorem mem_ready {u : β → Fin 3 → Prop} {c : Fin 3} :
    c ∈ ready Q u ↔ (refused Q u c).card + 2 ≤ Q.card := by
  classical
  have sub : refused Q u c ⊆ Q := fun _ h => (mem_refused.mp h).1
  have t := card_le_card sub
  simp only [ready,mem_filter,mem_univ,true_and,card_sdiff_of_subset sub]
  omega

theorem ready_omit {u : β → Fin 3 → Prop} :
    ∃ drop : Fin 3 → Finset β, ∀ c, drop c ⊆ Q ∧
      (∀ y ∈ drop c, ¬u y c) ∧
      (c ∈ ready Q u → (drop c).card = 2) ∧
      (c ∉ ready Q u → drop c = ∅) := by
  classical
  suffices ∀ c, ∃ E : Finset β, E ⊆ Q ∧ (∀ y ∈ E, ¬u y c) ∧
        (c ∈ ready Q u → E.card = 2) ∧ (c ∉ ready Q u → E = ∅) by
    choose p h using this
    exact ⟨p,h⟩
  intro c
  by_cases e : c ∈ ready Q u
  · have size := mem_ready.mp e
    have low : 2 ≤ (Q \ refused Q u c).card := by
      rw [card_sdiff_of_subset (show refused Q u c ⊆ Q from fun _ h => (mem_refused.mp h).1)]
      omega
    obtain ⟨E,i,j⟩ := le_card_iff_exists_subset_card.mp low
    refine ⟨E,i.trans sdiff_subset,?_,fun _ => j,fun v => (v e).elim⟩
    intro y z k
    exact (mem_sdiff.mp (i z)).2 (mem_refused.mpr ⟨(mem_sdiff.mp (i z)).1,k⟩)
  exact ⟨∅,empty_subset _,by simp,fun v => (e v).elim,fun _ => rfl⟩

theorem ready_four {u : β → Fin 3 → Prop} (n : Q.card = 4)
    (low : ∀ c, (refused Q u c).card ≤ 2) : ready Q u = univ := by
  exact eq_univ_of_forall (fun c => mem_ready.mpr (by rw [n];have := low c;omega))

end Sauer.Anchors
