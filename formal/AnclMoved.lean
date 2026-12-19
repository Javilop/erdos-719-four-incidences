import AnclInlet
import MulSwitch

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
/-- An edge witnessed before the change, with its first record
different from the redirected member. -/
def Trace (M F : Family α) (w : Loom α) (T : Finset α) (x y : Slot α) : Prop :=
  ∃ G, Tie M F w G x y ∧ G ≠ T

/-- Admissible pairings on an old page after deleting T. -/
def Removed (M F : Family α) (w : Loom α) (T U : Finset α) : Prop :=
  ∃ ρ, Weave ((page M F w.s U).erase T) (send w.s) ρ ∧
    ∀ A B, ρ A B → Trace M F w T (send w.s A) (send w.s B)

def Quiet (M F : Family α) (w : Loom α) (T : Finset α) : Prop :=
  ∀ U, Removed M F w T U

theorem Trace.move (h : Trace M F w T p q) (e : p = x) (f : q = y) :
    Trace M F w T x y := by
  rwa [← e,← f]

theorem removed_idle (b : Sound M F w) (i : T ∉ page M F w.s U) : Removed M F w T U := by
  rw [Removed, erase_eq_of_notMem i]
  refine ⟨_,b.routes U,?_⟩
  intro A B e
  exact ⟨A,.inr (.inr ⟨U,B,e,rfl,rfl⟩),fun h => i (h ▸ (b.routes U).left e)⟩

theorem quiet_normal (b : Sound M F w) (h : Normal M F w T p q) :
    Quiet M F w T :=
  fun _ => removed_idle b (fun t => page_out t h.2.1)

theorem quiet_record (b : Sound M F w) (h : Removed M F w T U)
    (e : T ∈ page M F w.s U) : Quiet M F w T := by
  intro W
  by_cases t : T ∈ page M F w.s W
  · exact (page_at e).symm.trans (page_at t) ▸ h
  exact removed_idle b t

theorem remove_outside (e : Wire M F w x y) (t : T ∈ page M F w.s U)
    (n : x ≠ send w.s T) : Trace M F w T x y := by
  obtain ⟨A,m⟩ := e
  refine ⟨A,m,?_⟩
  rintro rfl
  rcases m with i|i|⟨_,_,_,i,_⟩
  · exact (mem_overlap.mp (page_overlap t)).2.1 i.1.1
  · exact page_out t i.2.1
  exact n i

end Sauer.Anchors
