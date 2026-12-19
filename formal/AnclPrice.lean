import AnclBundle

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {ι κ : Type*} {L V : Finset ι} {score : ι → ℕ} {colors : ι → Finset (Fin 3)}
variable {key : ι → κ} {u v : ι}
/-- Local accounting after shifting one reservation to each
companion. Either the component pays for its own colors, or it
has two credits and a different positive contributor to the same
face. In the latter case the whole face is paid for at once. -/
def Account (L : Finset ι) (key : ι → κ) (colors : ι → Finset (Fin 3))
    (score : ι → ℕ) (u : ι) : Prop :=
  4 + (colors u).card ≤ score u ∨
    (6 ≤ score u ∧ ∃ v ∈ L, u ≠ v ∧ key v = key u ∧ 5 ≤ score v)

theorem Account.low (a : Account L key colors score u) : 4 ≤ score u := by
  rcases a with h|⟨h,_⟩ <;> omega

theorem fiber_cost [DecidableEq κ] (h : ∀ u ∈ L, Account L key colors score u) (k : κ) :
    ((L.filter (fun u => key u = k)).biUnion colors).card ≤
      ∑ u ∈ L with key u = k, (score u - 4) := by
  classical
  by_cases t : ∀ u ∈ L.filter (fun u => key u = k), (colors u).card ≤ score u - 4
  · exact card_biUnion_le.trans (sum_le_sum t)
  push Not at t
  obtain ⟨u,i,g⟩ := t
  obtain ⟨l,e⟩ := mem_filter.mp i
  rcases h u l with b|⟨b,v,j,n,f,c⟩
  · omega
  have r : ({u,v} : Finset ι) ⊆ L.filter (fun u => key u = k) :=
    insert_subset i (singleton_subset_iff.mpr (mem_filter.mpr ⟨j,f.trans e⟩))
  apply (ceiling3 _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg r
    (f := fun u => score u - 4) (fun _ _ _ => Nat.zero_le _))
  rw [sum_insert (by simp [n]),sum_singleton]
  omega

def ledger [DecidableEq κ] (L : Finset ι) (key : ι → κ)
    (colors : ι → Finset (Fin 3)) (c : Fin 3) : Finset κ :=
  (L.filter fun u => c ∈ colors u).image key

theorem mem_ledger [DecidableEq κ] {c : Fin 3} {k : κ} :
    k ∈ ledger L key colors c ↔ ∃ u ∈ L, k = key u ∧ c ∈ colors u := by
  constructor
  · intro l
    obtain ⟨u,v,rfl⟩ := mem_image.mp l
    exact ⟨u,(mem_filter.mp v).1,rfl,(mem_filter.mp v).2⟩
  rintro ⟨u,v,rfl,k⟩
  exact mem_image_of_mem key (mem_filter.mpr ⟨v,k⟩)

end Sauer.Anchors
