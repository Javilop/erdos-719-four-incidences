import AnclParts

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
variable {G₁ G₂ : Finset α}
def Repeated (M F : Family α) (w : Loom α) (U : Finset α) (p : Slot α) : Prop :=
  ∃ T ∈ page M F w.s U, ∃ P ∈ page M F w.s U, T ≠ P ∧ send w.s T = p ∧ send w.s P = p

def NoTrail (w : Loom α) (Q : Finset (Slot α)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, ∀ U T P, ¬Trail w U T P p q

/-- Sufficient local facts for the end of Section 6. -/
structure CleanEntry (M F : Family α) (w : Loom α) (Q : Finset (Slot α)) : Prop where
  free : ∀ p ∈ Q, Light M F p
  pattern : ∀ p ∈ Q, ∀ q ∈ Q, ∀ U T P, Trail w U T P p q →
    Repeated M F w U p ∨ Repeated M F w U q
  exact_normal : NoTrail w Q → ∀ p ∈ Q, ∀ q ∈ Q, ∀ T, Normal M F w T p q →
    (contacts M T).card ≤ 2
  exact_aux : ∀ p ∈ Q, ∀ U, Repeated M F w U p → ∀ T ∈ page M F w.s U,
    send w.s T = p → (contacts M T).card ≤ 2

theorem Repeated.ne (a : Bounds M F) (b : Sound M F w) (k : Repeated M F w U p)
    (l : Light M F p) (e : Trail w U T P p q) : p.1 ≠ q.1 := by
  obtain ⟨G,i,H,t,n,f,g⟩ := k
  obtain ⟨_,r,h⟩ := trail_page b e
  have x : P ≠ G := fun v => h (f.symm.trans ((congrArg (send w.s) v.symm).trans e.2.2.symm))
  have y : P ≠ H := fun v => h (g.symm.trans ((congrArg (send w.s) v.symm).trans e.2.2.symm))
  rw [e.2.2]
  exact (b.panel.third a.maximum a.uniform a.bound (on_page.mp i).2
    (on_page.mp t).2 (on_page.mp r).2 n x y f g l).symm

theorem CleanEntry.distinct (a : Bounds M F) (b : Sound M F w) (v : Full M F w Q) (r : CleanEntry M F w Q) :
    Set.InjOn (fun p : Slot α => atRow p) (↑Q : Set (Slot α)) := by
  intro p i q j eq
  by_contra n
  obtain ⟨T,k|k|⟨U,P,f⟩⟩ := v.2.2 _ i _ j n
  · have x := (k.in_clan b).1.2
    have d := (r.free _ i).1
    rw [x,k.1.2] at d
    omega
  · exact (k.supplies b).2.2 eq
  rcases r.pattern _ i _ j _ _ _ f with g|g
  · exact g.ne a b (r.free _ i) f eq
  exact g.ne a b (r.free _ j) (trail_flip b f) eq.symm

theorem CleanEntry.positions (a : Bounds M F) (b : Sound M F w) (v : Full M F w Q) (r : CleanEntry M F w Q) :
    Positions M F atRow faceOf Q := by
  refine ⟨v.2.1,fun p i => row_live (v.1 i),fun _ i => (r.free _ i).1,?_,r.distinct a b v⟩
  intro p i
  obtain ⟨d,k,n,e,_⟩ := exactly_free (r.free _ i)
  exact ⟨d,k,n,e⟩

end Sauer.Anchors
