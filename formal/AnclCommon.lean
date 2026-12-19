import AnclDuel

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
variable {step pigment : α → α}
open Sauer.Products

theorem Offer.overlap (p : Offer M F W R Y H)
    (m : MaximalSize F M) (sz : Uniform 4 F) :
    (Y ∩ H).card = 2 := by
  have n4 := sz _ (m.1 p.bridge.flip.left.1)
  have a := near_bound n4 p.bridge.flip.left.2
  have b := near_bound n4 p.privateAt.hit
  have c := card_union_add_card_inter (R ∩ Y) (R ∩ H)
  have s := card_le_card (show R ∩ Y ∪ R ∩ H ⊆ R from
    union_subset inter_subset_left inter_subset_left)
  have t := far_bound (sz _ p.bridge.member) (sz _ p.privateAt.mem) p.clear
  have k := card_le_card (show (R ∩ Y) ∩ (R ∩ H) ⊆ Y ∩ H from
    inter_subset_inter inter_subset_right inter_subset_right)
  omega

theorem overlap_three (size : Y.card = 4) (meet : (Y ∩ H).card = 2)
    (i : a ∈ Y) (j : b ∈ Y) (k : c ∈ Y) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    a ∈ H ∨ b ∈ H ∨ c ∈ H := by
  by_contra! h
  have sub : ({a,b,c} : Finset α) ⊆ Y \ H :=
    insert_subset (mem_sdiff.mpr ⟨i,h.1⟩) (insert_subset (mem_sdiff.mpr ⟨j,h.2.1⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨k,h.2.2⟩)))
  have s := card_le_card sub
  rw [card_insert_of_notMem (by simp [ab,ac]),card_insert_of_notMem (by simp [bc]),
    card_singleton] at s
  have := card_sdiff_add_card_inter Y H
  omega

theorem Duel.on_root (p : Duel M F U B I e d tail wing W R Y H) :
    ∃ b ∈ W ∩ U, b ∈ Y := by
  obtain ⟨a,i,b,j,l⟩ := one_lt_card.mp (show 1 < (W ∩ U).card by rw [p.root_pair];decide)
  by_cases k : a ∈ Y
  · exact ⟨_,i,k⟩
  exact ⟨_,j,p.right.bridge.left.2.keep (mem_inter.mp i).1 k (mem_inter.mp j).1 l.symm⟩

theorem small_meet (h : H.card = 4) (n : N.card = 4) (f : ¬Touch H N)
    (i : a ∈ H) (j : b ∈ H) (u : a ∈ N) (v : b ∈ N) (d : a ≠ b) :
    H ∩ N = {a,b} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨i,u⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨j,v⟩))) ?_
  rw [card_insert_of_notMem (by simp [d]),card_singleton]
  exact far_bound h n f

end Sauer.Anchors
