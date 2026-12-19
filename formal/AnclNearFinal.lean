import AnclPaper
import AnclTwice
import MulLit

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
/-- The only remaining input concerns order at a four-marked page.
All restrictions on third contacts follow from saturation and minimality. -/
def Repeats (M F : Family α) (w : Loom α) (Q : Finset (Slot α)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, ∀ U T P, Trail w U T P p q →
    Repeated M F w U p ∨ Repeated M F w U q

theorem completes_page (a : Bounds M F) (b : Sound M F w)
    (z : Best M F w) (g : Full M F w Q) (h : Repeats M F w Q) : CleanEntry M F w Q :=
  ⟨fun _ i => g.lit z b a i,h,
    fun _ _ i _ j _ e => ordinary_exact a b g z i j e,
    fun _ i _ v _ t x => auxiliary_exact a b g z i v t x⟩

theorem cover_of_repeats (a : Bounds M F)
    (h : ∀ w, Sound M F w → Best M F w → ∀ Q, Full M F w Q → Repeats M F w Q) :
    Desired F M 3 :=
  local_of_clean a fun w b z Q g => completes_page a b z g (h w b z Q g)

end Sauer.Anchors
