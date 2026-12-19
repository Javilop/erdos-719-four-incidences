import OrHall

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

open Sauer.Exchanges.Triples

/-- At each released position, avoid the colour of the released mark.
A position that is not released forbids nothing. -/
def payable (Q : Finset β) (deny : β → Option (Fin 3)) : Finset (Fin 3) := by
  classical
  exact univ.filter fun c => ∃ x ∈ Q, deny x ≠ some c

theorem mem_payable {deny : β → Option (Fin 3)} {c : Fin 3} :
    c ∈ payable Q deny ↔ ∃ x ∈ Q, deny x ≠ some c := by
  classical
  exact ⟨fun i => (mem_filter.mp i).2,fun e => mem_filter.mpr ⟨mem_univ _,e⟩⟩

theorem blocked {deny : β → Option (Fin 3)} {c : Fin 3} (n : c ∉ payable Q deny) :
    ∀ x ∈ Q, deny x = some c :=
  fun _ i => Classical.byContradiction fun e => n (mem_payable.mpr ⟨_,i,e⟩)

theorem payable_size (q : Q.Nonempty) (deny : β → Option (Fin 3)) :
    2 ≤ (payable Q deny).card := by
  obtain ⟨x,i⟩ := q
  have b : ((univ : Finset (Fin 3)) \ payable Q deny).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro c u d v
    exact Option.some.inj ((blocked (mem_sdiff.mp u).2 _ i).symm.trans
      (blocked (mem_sdiff.mp v).2 _ i))
  have k := card_sdiff_add_card_eq_card (subset_univ (payable Q deny))
  simp only [card_univ,Fintype.card_fin] at k
  omega

/-- The nonempty colour lists have distinct representatives. If a colour
is missing, all released marks have precisely that colour. -/
theorem lateral (Q : Finset β) (big : 3 ≤ Q.card) (deny : β → Option (Fin 3)) :
    ∃ p : Fin 3 → β, Set.InjOn p (payable Q deny) ∧
      ∀ c ∈ payable Q deny, p c ∈ Q ∧ deny (p c) ≠ some c := by
  classical
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < Q.card by omega)
  let : Inhabited β := ⟨x⟩
  let T (c : Fin 3) := Q.filter fun y => deny y ≠ some c
  have h : Enough T (payable Q deny) ∅ := by
    intro W s
    rw [sdiff_empty]
    by_cases b : W.card ≤ 1
    · by_cases n : W.Nonempty
      · obtain ⟨c,i⟩ := n
        obtain ⟨y,j,g⟩ := mem_payable.mp (s i)
        exact b.trans (card_pos.mpr
          ⟨y,mem_biUnion.mpr ⟨c,i,mem_filter.mpr ⟨j,g⟩⟩⟩)
      simp [not_nonempty_iff_eq_empty.mp n]
    obtain ⟨c,i,d,j,e⟩ := one_lt_card.mp (lt_of_not_ge b)
    have m : Q ⊆ W.biUnion T := by
      intro y a
      by_cases k : deny y = some c
      · exact mem_biUnion.mpr ⟨d,j,mem_filter.mpr
          ⟨a,fun z => e (Option.some.inj (k.symm.trans z))⟩⟩
      exact mem_biUnion.mpr ⟨c,i,mem_filter.mpr ⟨a,k⟩⟩
    have := card_le_univ W
    rw [Fintype.card_fin] at this
    exact this.trans (big.trans (card_le_card m))
  obtain ⟨p,hp,u⟩ := h.assign
  refine ⟨p,fun _ i _ j => u _ i _ j,?_⟩
  intro c i
  obtain ⟨y,j,_,v⟩ := hp c i
  rw [v]
  exact mem_filter.mp j

end Sauer.Anchors
