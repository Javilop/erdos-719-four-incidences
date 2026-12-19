import AnclHits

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

theorem tri_bar (q : B.card = 2) (h : H.card = 4) (p : b ∈ B)
    (a : b ∈ H) (r : i ∈ H) (s : j ∈ H) (t : i ∉ B) (u : j ∉ B) (d : i ≠ j) :
    Touch H (bar B i j) := by
  have bi : b ≠ i := fun e => t (e ▸ p)
  have bj : b ≠ j := fun e => u (e ▸ p)
  have g : ({b,i,j} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [bi,bj]),card_insert_of_notMem (by simp [d]),
      card_singleton]
  have k : (bar B i j).card = 4 := by
    rw [bar,card_insert_of_notMem (by simp [d.symm,u]),card_insert_of_notMem t,q]
  exact touching_face (h.trans k.symm) (C := {b,i,j}) (by rw [g,h])
    (insert_subset a (insert_subset r (singleton_subset_iff.mpr s)))
    (insert_subset (mem_bar.mpr (.inr (.inr p))) (insert_subset (mem_bar.mpr (.inr (.inl rfl)))
      (singleton_subset_iff.mpr (mem_bar.mpr (.inl rfl)))))

theorem Offer.meet_row (m : MaximalSize F M) (sz : Uniform 4 F)
    (p : Offer M F W R Y H) : Y ∩ H ⊆ R := by
  have r := p.bridge.flip.left.1
  have n4 := sz _ (m.1 r)
  have a := near_bound n4 p.bridge.flip.left.2
  have b := near_bound n4 p.privateAt.hit
  have c := card_union_add_card_inter (R ∩ Y) (R ∩ H)
  have s := card_le_card (show R ∩ Y ∪ R ∩ H ⊆ R from
    union_subset inter_subset_left inter_subset_left)
  have t := far_bound (sz _ p.bridge.member) (sz _ p.privateAt.mem) p.clear
  have eq := eq_of_subset_of_card_le
    (show (R ∩ Y) ∩ (R ∩ H) ⊆ Y ∩ H from
      inter_subset_inter inter_subset_right inter_subset_right) (by omega)
  rw [← eq]
  exact inter_subset_left.trans inter_subset_left

/-- Two spoke contacts force the private tip into the common base.
That tip is absent from the partner connector Y. -/
theorem Source.missing (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I)
    (n : i ≠ j) (p : Offer M F W R Y H)
    (l : Touch H (bar B e i)) (g : Touch H (bar B e j))
    (hu : ¬Touch H U) (hr : ∀ a ∈ I, ¬Touch H (bar B a (tail a)))
    (re : ∀ a ∈ I, ¬Touch R (bar B e a)) (rj : ¬Touch R (bar B i j)) :
    ∃ b ∈ B, H = {b,e,i,j} ∧ b ∉ Y ∧ b ∉ R := by
  have h := p.privateAt
  have r := p.bridge.flip.left.1
  obtain ⟨a,x,o⟩ := Sauer.Exchanges.Triples.outside m sz r h.mem h.out h.hit
  have n4 := sz _ (m.1 r)
  have h4 := sz _ h.mem
  obtain ⟨b,t,eq⟩ := q.two_hits m sz u v n h4 l g hu hr
  have ij := tri_bar q.two h4 t (by rw [eq];simp) (i := i) (j := j)
    (by rw [eq];simp) (by rw [eq];simp) (q.foreign u).1 (q.foreign v).1 n
  have xi := (blocker n4 (sz _ (q.offer _ u).bridge.member) o
    (fun z => re _ u z.symm) l.symm).1
  have xj := (blocker n4 (sz _ (q.offer _ v).bridge.member) o
    (fun z => re _ v z.symm) g.symm).1
  have xij := (blocker n4 (sz _ (q.link _ u _ v n).member) o
    (fun z => rj z.symm) ij.symm).1
  have xh := o.fresh
  have u' := (q.foreign u).1
  have v' := (q.foreign v).1
  have e' := q.first
  have xb : x = b := by
    rw [eq] at xh
    simp only [mem_bar,mem_insert,mem_singleton] at xi xj xij xh
    grind
  refine ⟨b,t,eq,?_,fun a => o.new (xb.symm ▸ a)⟩
  intro by'
  exact o.new (p.meet_row m sz (mem_inter.mpr ⟨xb.symm ▸ by',o.fresh⟩))

end Sauer.Anchors
