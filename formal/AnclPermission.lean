import AnclRevise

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
/-- Every new edge must go from p to the *same* external vertex y. -/
def Permitted (M F : Family α) (w : Loom α) (T : Finset α)
    (p y x z : Slot α) : Prop :=
  Trace M F w T x z ∨ duo p y x z

def Admits (M F : Family α) (w : Loom α) (T U : Finset α)
    (p r y : Slot α) : Prop :=
  ∃ ρ, Weave (page M F (revise w.s T p r) U) (send (revise w.s T p r)) ρ ∧
    ∀ A B, ρ A B → Permitted M F w T p y
      (send (revise w.s T p r) A) (send (revise w.s T p r) B)

theorem admits_old (h : Removed M F w T U)
    (t : T ∉ page M F (revise w.s T p r) U) (y : Slot α) : Admits M F w T U p r y := by
  obtain ⟨ρ,i,f⟩ := h
  have g : ∀ A ∈ (page M F w.s U).erase T, send (revise w.s T p r) A = send w.s A :=
    fun _ e => send_unrevised _ _ _ (mem_erase.mp e).1
  refine ⟨ρ,by rw [smaller t];exact weave_change i g,?_⟩
  intro A B e
  exact .inl ((f A B e).move (g _ (i.left e)).symm (g _ (i.left (i.flip e))).symm)

theorem erase_old (h : T ∉ page M F w.s U) (v : w.r U A B) (b : Sound M F w) :
    Trace M F w T (send (revise w.s T p r) A) (send (revise w.s T p r) B) := by
  have m := b.routes U
  have na : A ≠ T := fun e => h (e ▸ m.left v)
  have nb : B ≠ T := fun e => h (e ▸ m.left (m.flip v))
  rw [send_unrevised _ _ _ na,send_unrevised _ _ _ nb]
  exact ⟨A,.inr (.inr ⟨U,B,v,rfl,rfl⟩),na⟩

theorem on_insert (a : Bounds M F) (b : Sound M F w)
    (g : Full M F w Q) (o : T ∉ page M F w.s U) :
    SaturatedAt (page M F w.s U) (send (revise w.s T p r)) (w.r U) Q := by
  intro A h d
  rw [send_unrevised _ _ _ (show A ≠ T from fun e => o (e ▸ h))] at d
  obtain ⟨P,k,_⟩ := g.paired b a d h
  exact ⟨P,k⟩

end Sauer.Anchors
