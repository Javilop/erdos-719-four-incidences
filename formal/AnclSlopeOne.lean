import AnclSlope

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}

theorem overflow (h : H.card = 4) (q : I.card = 3)
    (u : a ∈ H) (v : b ∈ H) (n : a ≠ b) (p : a ∉ I) (r : b ∉ I)
    (t : I ⊆ H) : False := by
  have k := card_le_card (insert_subset u (insert_subset v t))
  rw [card_insert_of_notMem (by simp [n,p]),card_insert_of_notMem r,q,h] at k
  omega

/-- All three alternative pairs must be met. Without the common
face, contacts of the two kinds are incompatible and either kind
alone needs five points. -/
theorem Slope.forced (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M)
    (sz : Uniform 4 F) (h : H.card = 4) (hu : ¬Touch H U)
    (hr : ∀ i ∈ I, ¬Touch H (bar B i (tail i)))
    (hit : ∀ i ∈ I, Touch H (bar B e i) ∨ Touch H (wing i)) :
    insert x B ⊆ H := by
  by_contra no
  by_cases c : ∃ i ∈ I, Touch H (bar B e i)
  · obtain ⟨i,u,l⟩ := c
    obtain ⟨e',_,_,_,b,t,w⟩ := q.at_contact m sz u h l hu (hr _ u)
    apply overflow h q.three e' w (fun a => q.first (a.symm ▸ t))
      (fun p => q.index _ p q.root_tip.1) (fun p => q.index _ p (q.core t))
    intro j v
    have g := (hit _ v).resolve_right (fun k => q.single m sz u v h l k no hu hr)
    exact (q.at_contact m sz v h g hu (hr _ v)).2.1
  have all (i) (v : i ∈ I) := q.parts m sz v h
    ((hit _ v).resolve_left (fun g => c ⟨_,v,g⟩)) no (hr _ v)
  obtain ⟨i,u⟩ := card_pos.mp (show 0 < I.card by rw [q.three];decide)
  obtain ⟨a,_,_,b,t,w⟩ := all _ u
  have card : (I.image tail).card = 3 := by rw [card_image_of_injOn q.inj,q.three]
  apply overflow h card a w (fun z => q.off (z.symm ▸ t))
  · intro j
    obtain ⟨y,i,k⟩ := mem_image.mp j
    exact q.no_tail _ i k.symm
  · intro j
    obtain ⟨y,i,k⟩ := mem_image.mp j
    exact (q.foreign i).2.1 (k.symm ▸ t)
  exact image_subset_iff.mpr fun _ l => (all _ l).2.1

theorem Slope.double (q : Slope M F U B I e d tail wing x)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (u : i ∈ I) (v : j ∈ I) (n : i ≠ j) (h : H.card = 4)
    (f : Touch H (wing i)) (g : Touch H (wing j)) (no : ¬insert x B ⊆ H)
    (hr : ∀ a ∈ I, ¬Touch H (bar B a (tail a))) :
    ∃ b ∈ B, H = {b,x,tail i,tail j} := by
  obtain ⟨a,k,_,b,t,w⟩ := q.parts m sz u h f no (hr _ u)
  have z := (q.parts m sz v h g no (hr _ v)).2.1
  exact ⟨b,t,four_eq h w a k z (fun r => q.off (r ▸ t))
    (fun r => (q.foreign u).2.1 (r ▸ t)) (fun r => (q.foreign v).2.1 (r ▸ t))
    (q.no_tail _ u) (q.no_tail _ v) (q.cross u v n).2.2⟩

end Sauer.Anchors
