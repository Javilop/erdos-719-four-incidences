import AnclIndex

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
/-- The matching graph may use all actual records and direct edges in
a complete component. Enlarging the list can only create more pairs. -/
def listed (M F : Family α) (w : Loom α) (Q : Finset (Slot α)) : Family α :=
  (overlap F M).filter fun T => ∃ p ∈ Q, ∃ q ∈ Q, Tie M F w T p q

def access (M F : Family α) (w : Loom α) (_Q : Finset (Slot α)) (T : Finset α)
    (p q : Slot α) := Tie M F w T p q

theorem on_listed : T ∈ listed M F w Q ↔ T ∈ overlap F M ∧
    ∃ p ∈ Q, ∃ q ∈ Q, Tie M F w T p q := mem_filter

theorem normal_listed (i : p ∈ Q) (j : q ∈ Q) (a : Normal M F w T p q) :
    T ∈ listed M F w Q := on_listed.mpr ⟨a.1,p,i,q,j,.inr (.inl a)⟩

theorem trail_listed (b : Sound M F w) (i : p ∈ Q) (j : q ∈ Q) (a : Trail w U T P p q) :
    T ∈ listed M F w Q := on_listed.mpr
  ⟨page_overlap (trail_page b a).1,p,i,q,j,.inr (.inr ⟨_,_,a⟩)⟩

theorem listed_valid (b : Sound M F w) (sz : Uniform 4 F) :
    Authorized (cliques (slots M F) (Wire M F w)) id (listed M F w) (access M F w) := by
  intro Q _ T i
  obtain ⟨g,p,x,q,y,z⟩ := on_listed.mp i
  exact ⟨sz _ (mem_overlap.mp g).1,p,x,q,y,tie_not_self b z,z⟩

theorem weak_record (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (i : T ∈ roster M F w.s U) (low : (marks M F U).card = 3) :
    (w.s T).1 ∈ Ordinary (slots M F) (Wire M F w) := by
  obtain ⟨s,_⟩ := b.panel.sender i
  refine mem_ordinary.mpr ⟨s.1,?_⟩
  intro Q v t
  obtain ⟨pick,a⟩ := full_star b m sz bound v t
  obtain ⟨_,_,_,j⟩ := a _ (added_to_budget s.2)
  obtain ⟨o,h,e⟩ := on_list.mp i
  rcases j with n|n|⟨W,P,f⟩
  · exact (mem_overlap.mp o).2.1 n.1.1
  · exact e n.2.1
  have g := (trail_page b f).1
  have z := (on_page.mp g).1
  rw [← page_at g,h] at z
  omega

end Sauer.Anchors
