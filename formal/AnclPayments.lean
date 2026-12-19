import AnclLateral

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

def purchases (Q : Finset β) (deny : β → Option (Fin 3)) : Finset (Fin 3) := by
  classical
  exact univ.filter fun c => ∃ x ∈ Q, deny x = some c

theorem mem_purchases {deny : β → Option (Fin 3)} {c : Fin 3} :
    c ∈ purchases Q deny ↔ ∃ x ∈ Q, deny x = some c := by
  classical
  exact ⟨fun i => (mem_filter.mp i).2,fun e => mem_filter.mpr ⟨mem_univ _,e⟩⟩

theorem paid_or_all (Q : Finset β) (deny : β → Option (Fin 3)) :
    (purchases Q deny).card ≤ 1 ∨ (payable Q deny).card = 3 := by
  by_cases e : ∀ c, c ∈ payable Q deny
  · have u := eq_univ_of_forall e
    right
    rw [u,card_univ,Fintype.card_fin]
  push Not at e
  obtain ⟨c,j⟩ := e
  have b : purchases Q deny ⊆ {c} := by
    intro i u
    obtain ⟨x,g,v⟩ := mem_purchases.mp u
    exact mem_singleton.mpr (Option.some.inj (v.symm.trans (blocked j _ g)))
  left
  exact (card_le_card b).trans (card_singleton _).le

theorem ceiling3 (C : Finset (Fin 3)) : C.card ≤ 3 := by
  simpa only [Fintype.card_fin] using card_le_univ C

/-- A bare four-position source spends four releases. A three-position
source spends three releases and one reserved row. -/
theorem one_budget (s : Q.Nonempty) (deny : β → Option (Fin 3)) :
    4 + (purchases Q deny).card ≤ (payable Q deny).card + 4 := by
  have := payable_size s deny
  have := ceiling3 (purchases Q deny)
  have := paid_or_all Q deny
  omega

/-- A companion adds a fourth release, three omissions, and at most
one new purchase. The reservation pays once, even with both components. -/
theorem companion_budget (s : Q.Nonempty) (deny : β → Option (Fin 3))
    (c : Fin 3) :
    8 + (insert c (purchases Q deny)).card ≤ (payable Q deny).card + 3 + 4 + 1 := by
  have := payable_size s deny
  have := ceiling3 (insert c (purchases Q deny))
  have := paid_or_all Q deny
  have := card_insert_le c (purchases Q deny)
  omega

end Sauer.Anchors
