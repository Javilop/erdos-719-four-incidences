import AnclPrice

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {ι κ : Type*} {L V : Finset ι} {score : ι → ℕ} {colors : ι → Finset (Fin 3)}
variable {key : ι → κ} {u v : ι}
/-- Count a purchase by its face and color, identifying coincidences
between components and companions. -/
theorem ledger_total [DecidableEq κ] (h : ∀ u ∈ L, Account L key colors score u) :
    4 * L.card + (∑ c, (ledger L key colors c).card) ≤ ∑ u ∈ L, score u := by
  let keys := L.image key
  let use := fun k => (L.filter (fun u => key u = k)).biUnion colors
  have item (c k) : k ∈ ledger L key colors c ↔ k ∈ keys ∧ c ∈ use k := by
    constructor
    · intro t
      obtain ⟨u,i,rfl,j⟩ := mem_ledger.mp t
      exact ⟨mem_image_of_mem key i,mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨i,rfl⟩,j⟩⟩
    rintro ⟨_,j⟩
    obtain ⟨u,i,g⟩ := mem_biUnion.mp j
    exact mem_ledger.mpr ⟨u,(mem_filter.mp i).1,(mem_filter.mp i).2.symm,g⟩
  have cost : (∑ c, (ledger L key colors c).card) = ∑ k ∈ keys, (use k).card := by
    have read (c) : (ledger L key colors c).card =
        ∑ k ∈ keys, (if c ∈ use k then 1 else 0 : ℕ) := by
      have g : ledger L key colors c = keys.filter (fun k => c ∈ use k) := by
        ext k
        rw [item,mem_filter]
      rw [g,← sum_filter,sum_const,smul_eq_mul,mul_one]
    simp_rw [read]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro k _
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]
  have mapped : ∀ u ∈ L, key u ∈ keys := fun _ i => mem_image_of_mem key i
  have t := sum_le_sum (s := keys) (fun k _ => fiber_cost h k)
  rw [sum_fiberwise_of_maps_to mapped] at t
  rw [cost]
  refine (Nat.add_le_add_left t _).trans ?_
  have eq : 4 * L.card = ∑ _u ∈ L, 4 := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [eq,← sum_add_distrib]
  exact sum_le_sum (fun u i => by have := (h u i).low;omega)

end Sauer.Anchors
