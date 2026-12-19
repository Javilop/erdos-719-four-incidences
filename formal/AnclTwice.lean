import AnclQuietPair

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
theorem quiet_repeated (a : Bounds M F) (b : Sound M F w) (g : Full M F w Q)
    (i : p ∈ Q) (v : Repeated M F w U p)
    (t : T ∈ page M F w.s U) (x : send w.s T = p) :
    Quiet M F w T := by
  obtain ⟨A,z,d,l⟩ := repeated_other v x
  have ct : send w.s T ∈ Q := x.symm ▸ i
  have ca : send w.s A ∈ Q := l.symm ▸ ct
  obtain ⟨P,k,h⟩ := g.paired b a ct t
  obtain ⟨B,m,j⟩ := g.paired b a ca z
  have s := ((b.routes U).different k).symm
  have r : send w.s B ≠ send w.s T := l ▸ ((b.routes U).different m).symm
  have n : send w.s P ≠ send w.s B := by
    intro e
    exact d (g.no_double b a i
      (.inr (.inr ⟨U,B,m,(l.trans x).symm,e⟩)) (.inr (.inr ⟨U,P,k,x.symm,rfl⟩)))
  have y := b.routes U
  have e := page_remove_three a b t (y.left (y.flip k)) (y.left (y.flip m)) z n s r l d
  exact quiet_record b (remove_using_pair g t e h j n s r l) t

theorem auxiliary_exact (a : Bounds M F) (b : Sound M F w) (g : Full M F w Q)
    (z : Best M F w) (i : p ∈ Q) (v : Repeated M F w U p)
    (t : T ∈ page M F w.s U) (x : send w.s T = p) :
    (contacts M T).card ≤ 2 := by
  obtain ⟨P,k,h⟩ := g.paired b a (x.symm ▸ i) t
  exact hidden_blocked a b g z i h (.inr (.inr ⟨U,P,k,x.symm,rfl⟩))
    (b.panel.beam (on_page.mp t).2 x).1 (quiet_repeated a b g i v t x)

end Sauer.Anchors
