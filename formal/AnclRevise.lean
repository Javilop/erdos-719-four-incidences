import AnclMoved

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {α : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B W G E : Finset α}
variable {p q l n u v r y x : Slot α} {s : Panel α} {w : Loom α}
variable {Q : Finset (Slot α)} {ρ : Finset α → Finset α → Prop}
variable {τ : Routing α}
def revise (s : Panel α) (T : Finset α) (p r : Slot α) : Panel α :=
  fun A => if A = T then (p,r) else s A

theorem revised (s : Panel α) (T : Finset α) (p r : Slot α) :
    revise s T p r T = (p,r) := if_pos rfl

theorem unrevised (s : Panel α) (p r : Slot α) (e : A ≠ T) :
    revise s T p r A = s A := if_neg e

theorem revise_sound (b : Sound M F w) (u : Choice M F T p r) :
    Selects M F (revise w.s T p r) := by
  intro A h
  by_cases e : A = T
  · subst A
    rw [revised]
    exact u
  rw [unrevised _ _ _ e]
  exact b.panel _ h

theorem send_revised (s : Panel α) (T : Finset α) (p r : Slot α) :
    send (revise s T p r) T = p := by
  rw [send,revised]

theorem send_unrevised (s : Panel α) (p r : Slot α) (e : A ≠ T) :
    send (revise s T p r) A = send s A :=
  congrArg Prod.fst (unrevised _ _ _ e)

theorem new_source (h : T ∈ page M F (revise s T p r) U) :
    r.1 = U ∧ r ∉ slots M F := by
  have e := page_at h
  have n := page_out h
  rw [revised] at e n
  exact ⟨e,n⟩

theorem unchanged (s : Panel α) (M F : Family α) (p r : Slot α) (U : Finset α)
    (e : A ≠ T) :
    A ∈ page M F (revise s T p r) U ↔ A ∈ page M F s U := by
  simp only [on_page,on_list,unrevised _ _ _ e]

theorem smaller (h : T ∉ page M F (revise s T p r) U) :
    page M F (revise s T p r) U = (page M F s U).erase T := by
  ext A
  by_cases e : A = T
  · subst A
    simp [h]
  rw [unchanged _ _ _ _ _ _ e,mem_erase]
  simp [e]

theorem bigger (h : T ∈ page M F (revise s T p r) U) :
    page M F (revise s T p r) U = insert T (page M F s U) := by
  ext A
  by_cases e : A = T
  · subst A
    simp [h]
  rw [unchanged _ _ _ _ _ _ e,mem_insert]
  simp [e]

end Sauer.Anchors
