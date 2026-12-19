import MulSwitch

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q r t l : Slot α}
variable {w : Loom α}
open Sauer.Anchors
variable {K J : Finset (Slot α)}

def switchHeads (w : Loom α) (U : Finset α) (p r : Slot α) : Loom α :=
  { w with h := fun V => if V = U then (p,r) else w.h V }

theorem Sound.swap_heads (b : Sound M F w) (i : InClan M F U p)
    (j : InClan M F U r) (d : p ≠ r) :
    Sound M F (switchHeads w U p r) := by
  refine ⟨b.panel, ?_, b.routes⟩
  intro V h
  by_cases e : V = U
  · subst V
    simp only [switchHeads, if_true]
    exact ⟨i,j,d⟩
  simpa only [switchHeads,if_neg e] using b.heads V h

theorem after_heads (w : Loom α) (U : Finset α) (p r : Slot α)
    (h : Tie M F (switchHeads w U p r) T q l) :
    (Tie M F w T q l ∧ T ≠ U) ∨ duo p r q l ∨
      (T = U ∧ T ∈ overlap F M) ∨
      (T = U ∧ ∃ V P, Trail w V T P q l) := by
  rcases h with ⟨c,d⟩|u|v
  · by_cases g : T = U
    · subst T
      exact .inr (.inl (by simpa only [switchHeads,if_true] using d))
    exact .inl ⟨.inl ⟨c,by simpa only [switchHeads,if_neg g] using d⟩,g⟩
  · by_cases g : T = U
    · exact .inr (.inr (.inl ⟨g,u.1⟩))
    exact .inl ⟨.inr (.inl u),g⟩
  by_cases g : T = U
  · exact .inr (.inr (.inr ⟨g,v⟩))
  exact .inl ⟨.inr (.inr v),g⟩

theorem after_group (b : Sound M F w) (h : U ∈ M)
    (e : Wire M F (switchHeads w U p r) q l) :
    (∃ T, Tie M F w T q l ∧ T ≠ U) ∨ duo p r q l := by
  obtain ⟨T,g⟩ := e
  rcases after_heads w U p r g with t|t|⟨rfl,t⟩|⟨rfl,V,P,t⟩
  · exact .inl ⟨T,t⟩
  · exact .inr t
  · exact ((mem_overlap.mp t).2.1 h).elim
  exact ((mem_overlap.mp (page_overlap (trail_page b t).1)).2.1 h).elim

theorem Full.no_home (g : Full M F w K) (z : Best M F w)
    (b : Sound M F w) (a : Bounds M F) (i : p ∈ K) (j : q ∈ K)
    (e : Home M F w U p q) : False := by
  obtain ⟨pU,_,ne⟩ := e.in_clan b
  obtain ⟨u,uU,up,uq⟩ := e.1.third a.maximum a.uniform p q
  have b' := b.swap_heads pU uU up.symm
  have lost : ¬ Wire M F (switchHeads w U p u) p q := by
    intro w'
    rcases after_group b e.1.1 w' with ⟨T,m,l⟩|⟨_,eq⟩|⟨_,eq⟩
    · exact l (g.no_double b a i m (.inl e))
    · exact uq eq.symm
    exact ne eq.symm
  have add : NewEdges M F w (switchHeads w U p u) p u p u := by
    intro x y he
    rcases after_group b e.1.1 he with ⟨T,h,_⟩|d
    · exact .inl ⟨T,h⟩
    exact .inr (.inl d)
  exact z.swap g b a b' i j ne lost add i i (fun _ => rfl)

end Sauer.FourUse
