import MulClan
import AnclRedirect

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q r t l : Slot α}

abbrev Routing (α : Type*) := Finset α → Finset α → Finset α → Prop

structure Loom (α : Type*) where
  s : Panel α
  h : Heads α
  r : Routing α

structure Sound (M F : Family α) (w : Loom α) : Prop where
  panel : Selects M F w.s
  heads : Picks M F w.h
  routes : ∀ V, Weave (page M F w.s V) (send w.s) (w.r V)

theorem loom_exists (m : MaximalSize F M) (sz : Uniform 4 F)
    (bound : Bounded F M) : ∃ w, Sound M F w := by
  obtain ⟨s,a⟩ := choose_contacts m sz
  obtain ⟨h,c⟩ := picks_exist m sz
  choose r b using choose_weave a m sz bound
  exact ⟨⟨s,h,r⟩,a,c,b⟩

def Home (M F : Family α) (w : Loom α) (U : Finset α) (p q : Slot α) : Prop :=
  Clan M F U ∧ duo (w.h U).1 (w.h U).2 p q

def Normal (M F : Family α) (w : Loom α) (T : Finset α) (p q : Slot α) : Prop :=
  T ∈ overlap F M ∧ (w.s T).2 ∈ slots M F ∧ duo (w.s T).1 (w.s T).2 p q

def Trail (w : Loom α) (V T P : Finset α) (p q : Slot α) : Prop :=
  w.r V T P ∧ p = send w.s T ∧ q = send w.s P

def Tie (M F : Family α) (w : Loom α) (T : Finset α) (p q : Slot α) : Prop :=
  Home M F w T p q ∨ Normal M F w T p q ∨ ∃ V P, Trail w V T P p q

def Wire (M F : Family α) (w : Loom α) (p q : Slot α) : Prop :=
  ∃ T, Tie M F w T p q

variable {w : Loom α}

theorem Home.in_clan (b : Sound M F w) (a : Home M F w U p q) :
    InClan M F U p ∧ InClan M F U q ∧ p ≠ q := by
  have t := b.heads U a.1
  rcases a.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  exact ⟨t.2.1, t.1,t.2.2.symm⟩

theorem Normal.supplies (b : Sound M F w) (a : Normal M F w T p q) :
    Supplied M F T p ∧ Supplied M F T q ∧ p.1 ≠ q.1 := by
  have t := b.panel T a.1
  have u := t.second.living a.2.1
  rcases a.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨t.first,u,t.apart⟩
  exact ⟨u,t.first,t.apart.symm⟩

theorem trail_page (b : Sound M F w) (a : Trail w V T P p q) :
    T ∈ page M F w.s V ∧ P ∈ page M F w.s V ∧ p ≠ q := by
  have h := b.routes V
  exact ⟨h.left a.1,h.left (h.flip a.1),by rw [a.2.1,a.2.2];exact h.different a.1⟩

theorem trail_supply (b : Sound M F w) (a : Trail w V T P p q) :
    Supplied M F T p ∧ p.1 ≠ V := by
  have h := (trail_page b a).1
  exact b.panel.beam (on_page.mp h).2 a.2.1.symm

theorem trail_flip (b : Sound M F w) (a : Trail w V T P p q) :
    Trail w V P T q p := ⟨(b.routes V).flip a.1,a.2.2,a.2.1⟩

theorem Wire.reverse (b : Sound M F w) (e : Wire M F w p q) :
    Wire M F w q p := by
  rcases e with ⟨T,⟨g,i⟩|⟨g,d,i⟩|⟨V,P,f⟩⟩
  · exact ⟨T,.inl ⟨g,duo_swap i⟩⟩
  · exact ⟨T,.inr (.inl ⟨g,d,duo_swap i⟩)⟩
  exact ⟨P,.inr (.inr ⟨V,T,trail_flip b f⟩)⟩

end Sauer.FourUse
