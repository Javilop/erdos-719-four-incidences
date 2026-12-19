import AnclTransition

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
theorem unused_third (b : Sound M F w) (a : Bounds M F) (g : Full M F w Q)
    (u : Choice M F T p r) (n₁ : (w.s T).1.1 ≠ r.1) (n₂ : (w.s T).2.1 ≠ r.1) :
    r ∉ Q := by
  intro i
  have v := u.second.living (g.1 i)
  rcases g.spent b a i v.2 with t|t
  · exact n₁ (congrArg Prod.fst t.symm)
  exact n₂ (congrArg Prod.fst t.symm)

/-- Redirect T wherever its third contact occurs, including the case
where the new page has three incumbent records. -/
theorem hidden_blocked (a : Bounds M F) (b : Sound M F w) (g : Full M F w Q)
    (z : Best M F w) (i : p ∈ Q) (j : q ∈ Q) (e : Tie M F w T p q)
    (h : Supplied M F T p) (k : Quiet M F w T) : (contacts M T).card ≤ 2 := by
  have o : T ∈ overlap F M := by
    obtain ⟨_,_,u⟩ := debit.mp h.2
    exact (entry.mp u).1
  suffices v : contacts M T ⊆ {(w.s T).1.1,(w.s T).2.1} from
    (card_le_card v).trans card_le_two
  intro U r
  by_contra n
  simp only [mem_insert,mem_singleton,not_or] at n
  have x : p.1 ≠ U := by
    rcases g.spent b a i h.2 with d|d
    · exact fun f => n.1 (f.symm.trans (congrArg Prod.fst d))
    exact fun f => n.2 (f.symm.trans (congrArg Prod.fst d))
  obtain ⟨l,rfl,d⟩ := retarget a.maximum a.uniform o h r x
  have u := unused_third b a g d (Ne.symm n.1) (Ne.symm n.2)
  obtain ⟨w',f,y,m,v⟩ := change_loom a b g d i u (Ne.symm n.2) k (mem_overlap.mp o).2.1
  exact permitted_swap b a g z e i j f m v

theorem ordinary_exact (a : Bounds M F) (b : Sound M F w) (g : Full M F w Q)
    (z : Best M F w) (i : p ∈ Q) (j : q ∈ Q) (e : Normal M F w T p q) :
    (contacts M T).card ≤ 2 :=
  hidden_blocked a b g z i j (.inr (.inl e)) (e.supplies b).1 (quiet_normal b e)

end Sauer.Anchors
