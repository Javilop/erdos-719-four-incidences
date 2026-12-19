import AnclHeld

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {J : Finset α} {k l z' : α} {r : α → β} {wing : α → Finset α} {gap peak : α → α}
variable {X X' : Family α}
open Sauer.Products
theorem Auxiliary.held (p : Auxiliary M F row face Q x N C D)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (a : C ∈ X) (b : D ∈ X) : Held M F (row x) ∅ N X :=
  .inr ⟨rfl,C,a,D,b,p.anchor m sz⟩

theorem Direct.held (p : Direct M F row face Q) (m : MaximalSize F M) (sz : Uniform 4 F)
    (c : Present Q face X) (h : (spotted M F row Q).card = 3)
    (l : w ∈ Q) (v : marks M F (row w) = ∅) :
    ∃ S, Held M F (row w) S ∅ X := by
  obtain ⟨B,J,e,d,z,wing,S,r⟩ := p.allocate m sz c h l v
  exact ⟨S,.inl ⟨rfl,B,J,e,d,z,wing,r⟩⟩

theorem Direct.unique_hold (p : Direct M F row face Q)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (c : Present Q face X) (h : (spotted M F row Q).card = 3) :
    ∃ w ∈ Q, (∃ S, Held M F (row w) S ∅ X) ∧
      ∀ x ∈ Q, x ≠ w → x ∈ spotted M F row Q := by
  classical
  have sub : spotted M F row Q ⊆ Q := fun _ h => (mem_spotted.mp h).1
  have n : (Q \ spotted M F row Q).card = 1 := by
    rw [card_sdiff_of_subset sub,p.size,h]
  obtain ⟨w,r⟩ := card_eq_one.mp n
  have t := mem_sdiff.mp (show w ∈ Q \ spotted M F row Q by rw [r];simp)
  have f : marks M F (row w) = ∅ := by
    by_contra v
    exact t.2 (mem_spotted.mpr ⟨t.1,nonempty_iff_ne_empty.mpr v⟩)
  refine ⟨w,t.1,p.held m sz c h t.1 f,?_⟩
  intro x l g
  by_contra z
  have k := mem_sdiff.mpr ⟨l,z⟩
  rw [r] at k
  exact g (mem_singleton.mp k)

end Sauer.Anchors
