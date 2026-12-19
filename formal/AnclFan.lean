import AnclTraceEnd

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
open Sauer.Products

/-- Three supporting rows, pairwise disjoint outside their root W,
cannot each take two elements of the same three-set if at most one
of its elements lies in W. -/
theorem fan_count (rows : Family α) (W L : Finset α)
    (n : 3 ≤ rows.card) (k : L.card = 3) (t : (W ∩ L).card ≤ 1)
    (r : ∀ R ∈ rows, 2 ≤ (R ∩ L).card)
    (d : ∀ R ∈ rows, ∀ T ∈ rows, R ≠ T → R ∩ T ⊆ W) : False := by
  let f (R : Finset α) := (R ∩ L) \ W
  have dis : Set.PairwiseDisjoint (rows : Set (Finset α)) f := by
    intro R i T j ne
    apply disjoint_left.mpr
    intro x g h
    obtain ⟨a,b⟩ := mem_sdiff.mp g
    apply b
    exact d R i T j ne (mem_inter.mpr
      ⟨(mem_inter.mp a).1,(mem_inter.mp (mem_sdiff.mp h).1).1⟩)
  have sub : rows.biUnion f ⊆ L \ W := by
    intro x l
    obtain ⟨_,_,a⟩ := mem_biUnion.mp l
    obtain ⟨i,j⟩ := mem_sdiff.mp a
    exact mem_sdiff.mpr ⟨(mem_inter.mp i).2,j⟩
  have s := card_le_card sub
  rw [card_biUnion dis] at s
  have b (R) (i : R ∈ rows) : 2 - (W ∩ L).card ≤ (f R).card := by
    have q := r _ i
    have := card_sdiff_add_card_inter (R ∩ L) W
    have u := card_le_card (show (R ∩ L) ∩ W ⊆ W ∩ L from
      subset_inter inter_subset_right (inter_subset_left.trans inter_subset_right))
    unfold f
    omega
  have l := (sum_le_sum b).trans s
  rw [sum_const,smul_eq_mul] at l
  have total := card_sdiff_add_card_inter L W
  rw [inter_comm] at total
  have low := Nat.mul_le_mul_right (2 - (W ∩ L).card) n
  omega

theorem Fork.fan (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (rows : Family α) (n : 3 ≤ rows.card)
    (d₀ : ∀ R ∈ rows, ∀ T ∈ rows, R ≠ T → R ∩ T ⊆ W)
    (f : ∀ R ∈ rows, ∃ Y H, Fork M F U N C D W R Z Y H) : False := by
  obtain ⟨R,i⟩ := card_pos.mp (show 0 < rows.card by omega)
  obtain ⟨Y,H,p⟩ := f R i
  have b := p.bounds h m sz
  refine fan_count rows W _ n b.1 b.2.1 ?_ d₀
  intro T j
  obtain ⟨Y,H,z⟩ := f T j
  exact (z.bounds h m sz).2.2.1.ge

end Sauer.Anchors
