import AnclPermission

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
theorem admits_new (a : Bounds M F) (b : Sound M F w) (g : Full M F w Q)
    (u : Choice M F T p r) (l : p ∈ Q) (o : r ∉ Q)
    (n : T ∉ page M F w.s U) (t : T ∈ page M F (revise w.s T p r) U) :
    ∃ y ∉ Q, Admits M F w T U p r y := by
  let f := send (revise w.s T p r)
  have fT : f T = p := send_revised _ _ _ _
  have x : Weave (page M F w.s U) f (w.r U) :=
    weave_change (b.routes U) fun _ e =>
      send_unrevised _ _ _ (fun h => n (h ▸ e))
  have z := page_size (revise_sound b u) a.maximum a.uniform a.bound U
  rw [bigger t] at z
  obtain ⟨y,h,ρ,d,k⟩ := weave_grow x o n (fT.symm ▸ l) z (on_insert a b g n)
  refine ⟨y,h,ρ,by rw [bigger t];exact d,?_⟩
  intro A B e
  rcases k A B e with v|v
  · exact .inl (erase_old n v b)
  rw [fT] at v
  exact .inr v

theorem single_recipient (a : Bounds M F) (b : Sound M F w) (g : Full M F w Q)
    (u : Choice M F T p r) (l : p ∈ Q) (o : r ∉ Q)
    (apart : (w.s T).2.1 ≠ r.1) (k : Quiet M F w T) :
    ∃ y ∉ Q, (r ∈ slots M F → r = y) ∧ ∀ U, Admits M F w T U p r y := by
  by_cases t : T ∈ page M F (revise w.s T p r) r.1
  · have n : T ∉ page M F w.s r.1 := fun e => apart (page_at e)
    obtain ⟨y,j,h⟩ := admits_new a b g u l o n t
    refine ⟨y,j,fun a => ((new_source t).2 a).elim,?_⟩
    intro U
    by_cases e : T ∈ page M F (revise w.s T p r) U
    · exact (new_source e).1 ▸ h
    exact admits_old (k U) e _
  refine ⟨_,o,fun _ => rfl,?_⟩
  intro U
  apply admits_old (k U)
  intro e
  exact t ((new_source e).1.symm ▸ e)

end Sauer.Anchors
