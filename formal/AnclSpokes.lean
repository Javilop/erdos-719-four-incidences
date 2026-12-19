import AnclPositions
import Mathlib.Tactic.Choose

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}

variable {z : β} {a b : α} {i j : β → α}

/-- If a third face were missing a point of the intersection, the
connector on the first and third would also touch the second row. -/
theorem Direct.common (q : Direct M F row face Q) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : x ∈ Q) (v : y ∈ Q) (n : x ≠ y) (l : z ∈ Q) :
    face x ∩ face y ⊆ face z := by
  intro a t
  obtain ⟨p,r⟩ := mem_inter.mp t
  by_contra miss
  have b : x ≠ z := fun e => miss (e ▸ p)
  have d : y ≠ z := fun e => miss (e ▸ r)
  have s : face y ⊆ face x ∪ face z := by
    intro w h
    by_cases c : w = a
    · exact mem_union_left _ (c.symm ▸ p)
    exact mem_union_right _ ((q.touch m sz v l d).keep r miss h c)
  have k := q.link _ u _ l b
  have g : Touch (row y) (face x ∪ face z) := touching_face
    (by rw [sz _ (m.1 (q.member _ v)),sz _ k.member])
    (by rw [q.toPositions.face_size m sz v,sz _ (m.1 (q.member _ v))])
    (q.toPositions.face_sub v) s
  exact (k.only (q.member _ v) g).elim
    (fun e => n (q.distinct u v e.symm)) (fun e => d (q.distinct v l e))

structure Spokes (M F : Family α) (row face : β → Finset α) (Q : Finset β)
    (B : Finset α) (i j : β → α) : Prop extends Direct M F row face Q where
  two : B.card = 2
  tip : ∀ x ∈ Q, i x ∉ B
  tail : ∀ x ∈ Q, j x ∉ insert (i x) B
  named : ∀ x ∈ Q, face x = insert (i x) B
  owner : ∀ x ∈ Q, row x = insert (j x) (face x)

theorem Direct.spokes (q : Direct M F row face Q) (m : MaximalSize F M)
    (sz : Uniform 4 F) :
    ∃ B i j, Spokes M F row face Q B i j := by
  classical
  obtain ⟨x,u,y,v,n⟩ := one_lt_card.mp (show 1 < Q.card by rw [q.size];decide)
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < (face x).card by
    rw [q.toPositions.face_size m sz u];decide)
  let : Nonempty α := ⟨a⟩
  let B := face x ∩ face y
  have two : B.card = 2 := q.pair m sz u v n
  have limb (z) (l : z ∈ Q) :
      ∃ s t : α, s ∉ B ∧ t ∉ insert s B ∧ face z = insert s B ∧
        row z = insert t (face z) := by
    have iz := q.common m sz u v n l
    have f := q.toPositions.face_size m sz l
    obtain ⟨s,a,b⟩ : ∃ s ∈ face z, s ∉ B := by
      by_contra! h
      have := card_le_card h
      omega
    have e : face z = insert s B :=
      (eq_of_subset_of_card_le (insert_subset a iz)
        (by rw [card_insert_of_notMem b,two,f])).symm
    obtain ⟨t,kt,_,et⟩ := q.fresh _ l
    exact ⟨s,t,b,by rw [← e,et];simp,e,by rw [et,insert_erase kt]⟩
  choose! i j h using limb
  exact ⟨B,i,j,q,two,fun _ l => (h _ l).1,fun _ l => (h _ l).2.1,
    fun _ l => (h _ l).2.2.1,fun _ l => (h _ l).2.2.2⟩

end Sauer.Anchors
