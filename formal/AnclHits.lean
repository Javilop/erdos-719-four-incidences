import AnclSource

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

/-- Three of the four points of a bar include a point of its base. -/
theorem hit_bar (h : H.card = 4) (l : Touch H (bar B i j)) :
    ∃ b ∈ B, b ∈ H := by
  by_contra! p
  have sub : H ∩ bar B i j ⊆ {i,j} := by
    intro x g
    obtain ⟨k,w⟩ := mem_inter.mp g
    have r := mem_bar.mp w
    have g : x ∉ B := fun t => p _ t k
    simp only [mem_insert,mem_singleton]
    grind
  have n := card_le_card sub
  have r : ({i,j} : Finset α).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have := near_bound h l
  omega

theorem Source.at_contact (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I)
    (h : H.card = 4) (l : Touch H (bar B e i)) (hu : ¬Touch H U)
    (hi : ¬Touch H (bar B i (tail i))) :
    e ∈ H ∧ i ∈ H ∧ d ∉ H ∧ tail i ∉ H ∧ ∃ b ∈ B, b ∈ H := by
  have a := blocker (sz _ (m.1 q.member)) h (q.join u) hu l
  have b := blocker (sz _ (m.1 (q.row u))) h (q.opp u) hi l
  exact ⟨b.1,a.1,a.2.1,b.2.1,hit_bar h l⟩

theorem four_eq (h : H.card = 4) (a₀ : a ∈ H) (b₀ : b ∈ H) (c₀ : c ∈ H)
    (d₀ : d ∈ H) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : H = {a,b,c,d} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset a₀ (insert_subset b₀ (insert_subset c₀ (singleton_subset_iff.mpr d₀)))
  rw [h,card_insert_of_notMem (by simp [ab,ac,ad]),
    card_insert_of_notMem (by simp [bc,bd]),card_insert_of_notMem (by simp [cd]),
    card_singleton]

theorem Source.two_hits (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I)
    (n : i ≠ j) (h : H.card = 4) (l : Touch H (bar B e i))
    (p : Touch H (bar B e j)) (hu : ¬Touch H U)
    (hr : ∀ a ∈ I, ¬Touch H (bar B a (tail a))) : ∃ b ∈ B, H = {b,e,i,j} := by
  obtain ⟨he,hi,_,_,b,t,w⟩ := q.at_contact m sz u h l hu (hr _ u)
  have hj := (q.at_contact m sz v h p hu (hr _ v)).2.1
  exact ⟨b,t,four_eq h w he hi hj (fun a => q.first (a ▸ t))
    (fun a => (q.foreign u).1 (a ▸ t)) (fun a => (q.foreign v).1 (a ▸ t))
    (fun a => q.index _ u (a ▸ q.root_tip.1))
    (fun a => q.index _ v (a ▸ q.root_tip.1)) n⟩

end Sauer.Anchors
