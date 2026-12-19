import AnclOnePage
import AnclSaving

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
variable {G E : Finset α} {l n : Slot α} {w : Loom α} {k : ℕ}
theorem ties_paid (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (t : Strategy M F (slots M F) (Wire M F w) atRow faceOf (listed M F w)
    (access M F w) (locks M F) O buy guardRows) (x : Tie M F w T p q) (y : Tie M F w P q p)
    (i : p ∈ O c) (j : q ∈ O c) : Pays (buy c) T ∨ Pays (buy c) P := by
  obtain ⟨Q,v,z,n,l⟩ := t.edges c p i q j ⟨_,x⟩
  rcases l with ⟨d,o,f⟩|⟨G,_,f,a|a⟩
  · have g := tie_not_self b x
    have e := read_direct b m sz d.toPositions z n (o _ z _ n g) (d.link _ z _ n g).exactRows
    have k := no_duplicate b m sz bound v z x (.inr (.inl e))
    exact .inl (k.symm ▸ f)
  · have k := no_duplicate b m sz bound v z x a
    exact .inl (k.symm ▸ f)
  have k := no_duplicate b m sz bound v n y a
  exact .inr (k.symm ▸ f)

theorem direct_paid (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (t : Strategy M F (slots M F) (Wire M F w) atRow faceOf (listed M F w)
    (access M F w) (locks M F) O buy guardRows) (i : T ∈ overlap F M)
    (l : (w.s T).1 ∈ O c) (d : (w.s T).2 ∈ O c) : Pays (buy c) T := by
  have v : Normal M F w T (w.s T).1 (w.s T).2 :=
    ⟨i,t.inside c d,.inl ⟨rfl,rfl⟩⟩
  exact (ties_paid b m sz bound t (.inr (.inl v)) (.inr (.inl (normal_reverse v))) l d).elim id id

theorem trail_clear (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (t : Strategy M F (slots M F) (Wire M F w) atRow faceOf (listed M F w)
    (access M F w) (locks M F) O buy guardRows) (i : w.r U T P)
    (l : T ∈ banned M F w.s O buy U c) (d : P ∈ banned M F w.s O buy U c) : False := by
  obtain ⟨_,x,n⟩ := mem_banned.mp l
  obtain ⟨_,y,g⟩ := mem_banned.mp d
  have f : Trail w U T P (w.s T).1 (w.s P).1 := ⟨i,rfl,rfl⟩
  exact (ties_paid b m sz bound t (.inr (.inr ⟨_,_,f⟩))
    (.inr (.inr ⟨_,_,trail_flip b f⟩)) x y).elim n g

end Sauer.Anchors
