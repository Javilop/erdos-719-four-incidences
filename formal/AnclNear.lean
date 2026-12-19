import AnclChain
import AnclPositions

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}

/-- Two nonadjacent rows have at most two points in common. -/
theorem far_bound (p : P.card = 4) (q : H.card = 4) (m : ¬Touch P H) :
    (P ∩ H).card ≤ 2 := by
  by_contra! h
  have t := card_sdiff_add_card_inter P H
  have f := card_sdiff_comm (p.trans q.symm)
  exact m ⟨by omega,by omega⟩

theorem near_bound (p : P.card = 4) (m : Touch P H) : 3 ≤ (P ∩ H).card := by
  have t := card_sdiff_add_card_inter P H
  have := m.1
  omega

theorem ground_far (m : MaximalSize F M) (sz : Uniform 4 F)
    (i : U ∈ M) (j : N ∈ M) (n : U ≠ N) : (U ∩ N).card ≤ 2 :=
  far_bound (sz _ (m.1 i)) (sz _ (m.1 j)) (fun h => n (m.2.1 _ i _ j h))

theorem common_two (m : MaximalSize F M) (sz : Uniform 4 F)
    (p : Connector M F U N C) (n : U ≠ N) :
    (U ∩ N).card = 2 ∧ U ∩ N ⊆ C := by
  have u := p.left
  have r := p.flip.left
  have d := near_bound (sz _ p.member) u.2.symm
  have e := near_bound (sz _ p.member) r.2.symm
  have q : C ∩ U ∪ C ∩ N ⊆ C := union_subset inter_subset_left inter_subset_left
  have l := (card_le_card q).trans (sz _ p.member).le
  have z := card_union_add_card_inter (C ∩ U) (C ∩ N)
  have f : (C ∩ U) ∩ (C ∩ N) ⊆ U ∩ N :=
    inter_subset_inter inter_subset_right inter_subset_right
  have t := card_le_card f
  have b := ground_far m sz u.1 r.1 n
  have eq := eq_of_subset_of_card_le f (by omega)
  exact ⟨by omega,by rw [← eq]; exact inter_subset_left.trans inter_subset_left⟩

/-- A set avoiding U can block a one-point variant of U only by
carrying the new point and exactly two old points. -/
theorem blocker (u4 : U.card = 4) (p4 : P.card = 4)
    (o : Owner U Y d s) (far : ¬ Touch P U) (hit : Touch P Y) :
    s ∈ P ∧ d ∉ P ∧ (P ∩ U).card = 2 := by
  have q := far_bound p4 u4 far
  have h := near_bound p4 hit
  have s₀ : s ∈ P := by
    by_contra n
    have j : P ∩ Y ⊆ P ∩ U := by
      intro a i
      obtain ⟨u,v⟩ := mem_inter.mp i
      exact mem_inter.mpr ⟨u,((o.mem.mp v).resolve_left (fun f => n (f ▸ u))).2⟩
    have := card_le_card j
    omega
  have sub : (P ∩ Y).erase s ⊆ P ∩ U := by
    intro a i
    obtain ⟨u,v⟩ := mem_erase.mp i
    obtain ⟨w,z⟩ := mem_inter.mp v
    exact mem_inter.mpr ⟨w,((o.mem.mp z).resolve_left u).2⟩
  have r := card_erase_of_mem (mem_inter.mpr ⟨s₀,o.fresh⟩)
  have t := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨s₀,fun i => o.not_hole (mem_inter.mp (mem_of_mem_erase
    (eq.symm ▸ (mem_inter.mpr ⟨i,o.hole⟩ : d ∈ P ∩ U)))).2,by omega⟩

theorem avoid_owner (u4 : U.card = 4) (p4 : P.card = 4)
    (o : Owner U Y d s) (far : ¬Touch P U) (k : d ∈ P) : ¬Touch P Y :=
  fun l => (blocker u4 p4 o far l).2.1 k

end Sauer.Anchors
