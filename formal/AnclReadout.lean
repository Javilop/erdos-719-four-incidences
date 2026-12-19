import AnclListed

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
theorem hole_contact (m : MaximalSize F M) (sz : Uniform 4 F) (w : U ∈ M)
    (i : d ∈ U) (t : T ∈ entries F M U d) : U ∈ contacts M T := by
  have n := sz U (m.1 w)
  have f := (mem_overlap.mp (entry.mp t).1).1
  exact in_contact.mpr ⟨w,touching_face (n.trans (sz T f).symm)
    (by rw [card_erase_of_mem i,n]) (erase_subset _ _) (entry.mp t).2⟩

theorem supply_contact (m : MaximalSize F M) (sz : Uniform 4 F) (i : Supplied M F T p) :
    p.1 ∈ contacts M T := by
  obtain ⟨d,a,t⟩ := debit.mp i.2
  exact hole_contact m sz (row_live i.1) (tag_recovers i.1 a).1 t

theorem listed_tips (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (i : T ∈ listed M F w Q) :
    ∃ p ∈ Q, ∃ q ∈ Q, p.1 ∈ contacts M T ∧
      ((Normal M F w T p q ∧ q.1 ∈ contacts M T ∧ p.1 ≠ q.1) ∨
      ∃ U P, Trail w U T P p q ∧ U ∈ contacts M T ∧ (marks M F U).card = 4) := by
  obtain ⟨o,p,k,q,l,e⟩ := on_listed.mp i
  rcases e with x|x|⟨U,P,f⟩
  · exact ((mem_overlap.mp o).2.1 x.1.1).elim
  · obtain ⟨h,r,n⟩ := x.supplies b
    exact ⟨p,k,q,l,supply_contact m sz h,.inl ⟨x,supply_contact m sz r,n⟩⟩
  have u := (trail_supply b f).1
  have y := (on_page.mp (trail_page b f).1)
  obtain ⟨w,_,d,a,_,t⟩ := b.panel.recipient y.2
  exact ⟨p,k,q,l,supply_contact m sz u,
    .inr ⟨_,_,f,hole_contact m sz w (mark_sub a) t,y.1⟩⟩

theorem short_two (a : Positions M F atRow faceOf Q) (i : p ∈ Q) (k : q ∈ Q)
    (u : contacts M T = {p.1,q.1}) (l : U ∈ contacts M T) :
    (marks M F U).card ≤ 1 := by
  rw [u,mem_insert,mem_singleton] at l
  rcases l with rfl|rfl
  · exact a.short _ i
  exact a.short _ k

theorem at_one (a : Positions M F atRow faceOf Q) (i : p ∈ Q) (k : q ∈ Q)
    (u : contacts M T = {p.1,q.1}) (h : l ∈ Q) (f : l.1 ∈ contacts M T) :
    l = p ∨ l = q := by
  rw [u,mem_insert,mem_singleton] at f
  exact f.imp (fun g => a.distinct h i g) (fun g => a.distinct h k g)

end Sauer.Anchors
