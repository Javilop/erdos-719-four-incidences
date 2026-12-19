import AnclPairRegister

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
theorem group_safe (b : Sound M F w) (r : ∀ Q, Clique (slots M F) (Wire M F w) Q → LiveEntry M F atRow faceOf Q (listed M F w Q))
    (t : Strategy M F (slots M F) (Wire M F w) atRow faceOf (listed M F w)
    (access M F w) (locks M F) O buy guardRows) (a : Clan M F U) (c : Fin 3) : ∃ d ∈ U, tag M F U d ∉ O c := by
  by_contra! h
  have g (p) (i : InClan M F U p) : p ∈ O c := by
    obtain ⟨z,e⟩ := i
    obtain ⟨T,_,d,k,_,rfl⟩ := Sauer.FourUse.live.mp z
    change T = U at e
    subst T
    exact h d k
  obtain ⟨x,y,_⟩ := b.heads _ a
  have z : Home M F w U (w.h U).1 (w.h U).2 := ⟨a,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨Q,k,i,_,_⟩ := t.edges c _ (g _ x) _ (g _ y) ⟨U,.inl z⟩
  have d : (marks M F (w.h U).1.1).card ≤ 1 := (r _ k).positions.short _ i
  rw [x.2,a.2] at d
  omega

theorem register_all (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (r : ∀ Q, Clique (slots M F) (Wire M F w) Q → LiveEntry M F atRow faceOf Q (listed M F w Q)) (t : Strategy M F (slots M F) (Wire M F w) atRow faceOf (listed M F w)
    (access M F w) (locks M F) O buy guardRows) : Register M F w.s O buy := by
  refine ⟨fun _ i _ l d => direct_paid b m sz bound t i l d,
    fun _ i e c => group_safe b r t ⟨i,e⟩ c,?_,fun _ _ e => four_safe b m sz bound t e⟩
  intro U _ e T i c d
  exact t.outside _ (weak_record b m sz bound i e) c d

/-- Elimination of the entire scheduling layer. The only hypothesis on complete
components is their local description by the two cases of Section 6. -/
theorem wired_covers (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (r : ∀ Q, Clique (slots M F) (Wire M F w) Q → LiveEntry M F atRow faceOf Q (listed M F w Q)) :
    ∃ X : Fin 3 → Family α, (∀ c, Uniform 3 (X c) ∧ Covers F (X c)) ∧
      (∑ c, (X c).card) ≤ 9 * M.card := by
  obtain ⟨O,buy,guardRows,t⟩ := strategy m sz (wire_subcubic b m sz bound)
    r (one_page b m sz bound) (listed_valid b sz) (locks_valid r)
  exact t.three_covers (register_all b m sz bound r t) b.panel m sz bound

theorem wired_cover (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (r : ∀ Q, Clique (slots M F) (Wire M F w) Q → LiveEntry M F atRow faceOf Q (listed M F w Q)) : Desired F M 3 := by
  obtain ⟨X,h,k⟩ := wired_covers b m sz bound r
  obtain ⟨c,l⟩ := one_cheap k
  exact ⟨_,(h c).1,(h c).2,l⟩

end Sauer.Anchors
