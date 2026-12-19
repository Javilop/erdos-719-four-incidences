import AnclHeldRoute

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
open Sauer.Products
variable {S : Finset α}
variable {ι : Type*} {L K T₀ : Finset ι} {slots : ι → Finset β} {links : ι → Family α}
variable {chosen : ι → β} {common target : ι → Finset α} {u v t₀ r₀ : ι}
variable {S₁ : Finset α}
theorem Board.mixed (p : Board M F L slots row face links chosen common target)
    (m : MaximalSize F M) (sz : Uniform 4 F) (l : u ∈ L) (t : Thin M F slots row target u)
    (a : x ∈ slots u) (b : Vacant M F row slots chosen (reserves M F L slots row common target) u y) (n : x ≠ y)
    (r : v ∈ reserves M F L slots row common target) (e : row x = row (chosen v)) :
    Route M F slots row face links chosen common (reserves M F L slots row common target) u := by
  classical
  by_cases k : 1 < (spotted M F row (slots u)).card
  · obtain ⟨i,h,j,f,z⟩ := one_lt_card.mp k
    exact p.one_held m sz l t a r e h f z
  have bound : 0 < (slots u \ (spotted M F row (slots u) ∪ {x,y})).card := by
    have z := card_union_le (spotted M F row (slots u)) {x,y}
    rw [card_insert_of_notMem (by simp [n]),card_singleton] at z
    have f := card_sdiff_add_card_inter (slots u) (spotted M F row (slots u) ∪ {x,y})
    have j := card_le_card (show slots u ∩ (spotted M F row (slots u) ∪ {x,y}) ⊆
      spotted M F row (slots u) ∪ {x,y} from inter_subset_right)
    rw [(p.entry _ l).size] at f
    omega
  obtain ⟨i,f⟩ := card_pos.mp bound
  simp only [mem_sdiff,mem_union,mem_insert,mem_singleton,not_or] at f
  obtain ⟨j,o,k₀,g⟩ := f
  rcases clean_or_held (chosen := chosen) (K := reserves M F L slots row common target) j (clean_of j o)
    with t'|⟨t₀,v₀,e₀⟩
  · exact .inl ⟨i,y,t',b,g⟩
  exact p.two_held m sz l t a j (Ne.symm k₀) r e v₀ e₀

theorem Board.route (p : Board M F L slots row face links chosen common target)
    (m : MaximalSize F M) (sz : Uniform 4 F) (l : u ∈ L) (t : Thin M F slots row target u) :
    Route M F slots row face links chosen common (reserves M F L slots row common target) u := by
  classical
  have sub : spotted M F row (slots u) ⊆ slots u := fun _ h => (mem_spotted.mp h).1
  have bound : 1 < (slots u \ spotted M F row (slots u)).card := by
    rw [card_sdiff_of_subset sub,(p.entry _ l).size]
    have := t.2
    omega
  obtain ⟨i,h,j,g,n⟩ := one_lt_card.mp bound
  obtain ⟨a,r⟩ := mem_sdiff.mp h
  obtain ⟨b,s⟩ := mem_sdiff.mp g
  have f := clean_or_held (chosen := chosen) (K := reserves M F L slots row common target) a (clean_of a r)
  have k := clean_or_held (chosen := chosen) (K := reserves M F L slots row common target) b (clean_of b s)
  rcases f with f|⟨v,u₀,e⟩ <;> rcases k with k|⟨z,t₀,d⟩
  · exact .inl ⟨i,j,f,k,n⟩
  · exact p.mixed m sz l t b f n.symm t₀ d
  · exact p.mixed m sz l t a k n u₀ e
  exact p.two_held m sz l t a b n u₀ e t₀ d

end Sauer.Anchors
