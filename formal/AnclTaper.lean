import AnclSource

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
/-- Relabel the three marked positions of an ordinary component by
their exterior points. Record a private member at each of them. -/
structure Taper (M F : Family α) (row face : β → Finset α) (Q : Finset β) (w : β)
    (B : Finset α) (i j : β → α) (J : Finset α) (r : α → β)
    (wing : α → Finset α) (gap peak : α → α) : Prop
    extends Spokes M F row face Q B i j where
  root : w ∈ Q
  three : J.card = 3
  index : ∀ a ∈ J, i (r a) = a
  position : ∀ a ∈ J, Wing M F row Q (r a) (wing a) (gap a) (peak a)
  different : ∀ a ∈ J, r a ≠ w
  listed : ∀ x ∈ Q, x ≠ w → i x ∈ J

theorem Spokes.taper (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q)
    (full : ∀ x ∈ Q, x ≠ w → (marks M F (row x)).Nonempty) :
    ∃ J r wing gap peak, Taper M F row face Q w B i j J r wing gap peak := by
  classical
  let J := (Q.erase w).image i
  have inj : Set.InjOn i (Q.erase w) := by
    intro x h y k l
    by_contra n
    exact (q.disjoint m sz (mem_of_mem_erase h) (mem_of_mem_erase k) n).1 l
  have three : J.card = 3 := by
    unfold J
    rw [card_image_of_injOn inj,card_erase_of_mem u,q.size]
  have choose (a) (v : a ∈ J) : ∃ x P d s, i x = a ∧ Wing M F row Q x P d s ∧ x ≠ w := by
    obtain ⟨x,h,rfl⟩ := mem_image.mp v
    obtain ⟨k,l⟩ := mem_erase.mp h
    obtain ⟨b,t⟩ := full _ l k
    obtain ⟨_,P,g,_⟩ := marked.mp t
    obtain ⟨d,s,h⟩ := Sauer.Exchanges.Triples.outside m sz (q.member _ l) g.mem g.out g.hit
    exact ⟨x,P,d,s,rfl,⟨l,g,h⟩,k⟩
  let : Nonempty β := ⟨w⟩
  let : Nonempty α := ⟨i w⟩
  choose! r wing gap peak h using choose
  exact ⟨J,r,wing,gap,peak,q,u,three,fun _ l => (h _ l).1,fun _ l => (h _ l).2.1,
    fun _ l => (h _ l).2.2,fun _ l n => mem_image_of_mem i (mem_erase.mpr ⟨n,l⟩)⟩

end Sauer.Anchors
