import AnclJoint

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
variable {payAt : Fin 3 → Family α} {outAt : ι → Fin 3 → Finset β}
theorem Tandem.join_total (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne)
    (s : LiveSolution M F (live K R) slots row face links demand omitAt buy release guardRows) :
    4 * K.card + (∑ c, (p.joinBuy buy c).card) ≤
      (∑ u ∈ K, ∑ c, (p.joinOmit omitAt u c).card) + release.card + guardRows.card := by
  have g : (∑ c, (p.joinBuy buy c).card) ≤ (∑ c, (buy c).card) + ∑ c, (p.pay c).card := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => card_union_le _ _
  have h : (live K R).card + (R.biUnion id).card = K.card := card_sdiff_add_card_eq_card p.subset
  have k : (∑ u ∈ live K R, ∑ c, (omitAt u c).card) +
      (∑ u ∈ R.biUnion id, ∑ c, (p.withdraw u c).card) =
      ∑ u ∈ K, ∑ c, (p.joinOmit omitAt u c).card := by
    rw [← sum_sdiff p.subset]
    congr 1
    · exact sum_congr rfl fun _ i => sum_congr rfl fun _ _ => congrArg card (p.untouched i _).symm
    exact sum_congr rfl fun _ i => sum_congr rfl fun _ _ => congrArg card (p.used i _).symm
  have := s.total
  have := p.total
  omega

theorem Tandem.join_once (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne)
    (s : LiveSolution M F (live K R) slots row face links demand omitAt buy release guardRows) (w : W ∈ M) (e : marks M F W = ∅)
    (a : 4 ≤ Y.card) (r : ∀ x ∈ Y, row x = W) (loc : ∀ x ∈ Y, ∃ u ∈ K, x ∈ slots u)
    (h : ∀ u ∈ K, ∀ x ∈ slots u, row x = W →
    x ∈ p.joinOmit omitAt u c ∧ x ∈ p.joinOmit omitAt u c') : c = c' := by
  by_contra n
  have g : ∀ u ∈ R.biUnion id, ∀ x ∈ slots u, row x = W →
    x ∈ p.withdraw u c ∧ x ∈ p.withdraw u c' := by
    intro u i x t f
    have d := h _ (p.subset i) _ t f
    rw [p.used i,p.used i] at d
    exact d
  apply n
  apply p.single w _ g
  apply a.trans
  apply card_le_card
  intro x i
  obtain ⟨u,j,k⟩ := loc _ i
  obtain ⟨b,d⟩ := h _ j _ k (r _ i)
  by_cases z : u ∈ R.biUnion id
  · obtain ⟨J,t,o⟩ := mem_biUnion.mp z
    obtain ⟨f,l⟩ := g _ z _ k (r _ i)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨J,t,mem_biUnion.mpr
      ⟨u,o,(p.twice t o n f l).1⟩⟩,r _ i⟩
  have l : u ∈ live K R := mem_sdiff.mpr ⟨j,z⟩
  rw [p.untouched l] at b d
  have b₀ := (s.once _ l _ _ _ b d).resolve_left n
  rw [r _ i,e] at b₀
  exact (not_nonempty_empty b₀).elim

end Sauer.Anchors
