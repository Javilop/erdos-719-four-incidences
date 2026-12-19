import AnclPairColour

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
open Sauer.Products
variable {S : Finset α}
variable {ι : Type*} {L K T₀ : Finset ι} {slots : ι → Finset β} {links : ι → Family α}
variable {chosen : ι → β} {common target : ι → Finset α} {u v t₀ r₀ : ι}
variable {S₁ : Finset α}
variable {x₀ y₀ : ι → β} {origin : ι → ι}
variable {job : ι → Job} {keep : ι → β}
variable {kind : Job} {r' : ι → Finset α}
variable {U' : Finset α}
open scoped Classical
variable {demand : Finset α → Fin 3} {C₀ P₀ H₀ : Finset ι}
variable {W : Finset α} {O : Fin 3 → Finset β} {R₀ : Family α}
variable {buy : Fin 3 → Family α} {direct : Prop} {count : ℕ} {c c' : Fin 3}
variable {F₀ : Finset α}
variable {omitAt : ι → Fin 3 → Finset β} {release guardRows : Family α}
variable {R : Finset (Finset ι)} {J J' : Finset ι}
variable {duo : ι → Finset β} {allowed : ι → Finset α → β → β → Prop}
variable {ends : Finset ι → Finset β} {rare : Finset ι → Fin 3} {a₀ : Finset ι → Finset α}
variable {colour : ι → Fin 3} {fixed : ι → Finset α} {Y : Finset β}
variable {dropOne : ι → β} {rv : ι → Finset β} {z₁ : Finset α}
/-- Each complete component of a matched pair contributes five
omissions. A common purchase serves both components in each
of their two simultaneous double-omission colors. -/
abbrev Tandem.withdraw (_p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (u : ι) (c : Fin 3) : Finset β :=
  if c = colour u then {dropOne u} else duo u

abbrev Tandem.pay (_p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (c : Fin 3) : Family α :=
  (R.filter fun J => c ≠ rare J).image a₀

theorem Tandem.triples (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (k : S ∈ p.pay c) : S.card = 3 := by
  obtain ⟨J,j,rfl⟩ := mem_image.mp k
  exact (p.choice _ (mem_filter.mp j).1).1

theorem Tandem.outgo (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) : (∑ c, (p.pay c).card) ≤ 2 * R.card := by
  calc
    _ ≤ ∑ c, (R.filter fun J => c ≠ rare J).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by
      simp_rw [card_filter]
      rw [sum_comm]
      have k (J : Finset ι) :
          (∑ c : Fin 3, if c ≠ rare J then 1 else 0 : ℕ) = 2 := by
        generalize rare J = z
        revert z
        decide
      simp_rw [k]
      simp [Nat.mul_comm]

theorem Tandem.inside (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (l : u ∈ R.biUnion id) (c) :
    p.withdraw u c ⊆ slots u := by
  obtain ⟨J,j,k⟩ := mem_biUnion.mp l
  unfold withdraw
  split
  · exact singleton_subset_iff.mpr (p.other _ j _ k).1
  exact ((p.choice _ j).2 _ k).inside

theorem Tandem.five (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (l : u ∈ R.biUnion id) :
    (∑ c, (p.withdraw u c).card) = 5 := by
  obtain ⟨J,j,k⟩ := mem_biUnion.mp l
  have t (c) : (p.withdraw u c).card = if c = colour u then 1 else 2 := by
    unfold withdraw
    split
    · exact card_singleton _
    exact ((p.choice _ j).2 _ k).size
  simp_rw [t]
  generalize colour u = z
  revert z
  decide

theorem Tandem.double (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (l : u ∈ R.biUnion id) (i : x ∈ p.withdraw u c)
    (t : y ∈ p.withdraw u c) (n : x ≠ y) :
    ∃ C ∈ links u, (∃ S ∈ p.pay c, S ⊆ C) ∧ (allowed u C x y ∨ allowed u C y x) := by
  obtain ⟨J,j,k⟩ := mem_biUnion.mp l
  unfold withdraw at i t
  by_cases h : c = colour u
  · rw [if_pos h] at i t
    exact (n ((mem_singleton.mp i).trans (mem_singleton.mp t).symm)).elim
  rw [if_neg h] at i t
  obtain ⟨C,d,s,w⟩ := ((p.choice _ j).2 _ k).paid _ i _ t n
  exact ⟨C,d,⟨_,mem_image_of_mem a₀ (mem_filter.mpr
    ⟨j,fun r => h (r.trans (p.same_color _ j _ k).symm)⟩),s⟩,w⟩

end Sauer.Anchors
