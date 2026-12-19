import AnclTandem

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
theorem Pairing.size (p : Pairing K links R) : (R.biUnion id).card = 2 * R.card := by
  have g : Set.PairwiseDisjoint (↑R : Set (Finset ι)) id := by
    intro J j J' k n
    exact p.sep _ j _ k n
  simp only [card_biUnion g,id_eq]
  rw [sum_congr (rfl : R = R) (fun _ j => p.two j)]
  simp [Nat.mul_comm]

theorem Pairing.subset (p : Pairing K links R) : R.biUnion id ⊆ K := by
  intro u l
  obtain ⟨J,j,k⟩ := mem_biUnion.mp l
  exact p.sub j k

theorem Tandem.total (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) :
    4 * (R.biUnion id).card + (∑ c, (p.pay c).card) ≤
      ∑ u ∈ R.biUnion id, ∑ c, (p.withdraw u c).card := by
  rw [sum_congr (rfl : R.biUnion id = R.biUnion id) (fun _ i => p.five i),
    sum_const,smul_eq_mul,p.size]
  have := p.outgo
  omega

theorem Tandem.twice (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (j : J ∈ R) (k : u ∈ J) (n : c ≠ c')
    (i : x ∈ p.withdraw u c) (t : x ∈ p.withdraw u c') :
    x ∈ duo u ∧ c ≠ rare J ∧ c' ≠ rare J := by
  have h := (p.other _ j _ k).2
  unfold withdraw at i t
  rw [p.same_color _ j _ k] at i t
  split at i <;> split at t <;> grind

theorem Tandem.single (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne) (w : W ∈ M)
    (s : 4 ≤ ((R.biUnion (fun J => J.biUnion duo)).filter fun x => row x = W).card)
    (h : ∀ u ∈ R.biUnion id, ∀ x ∈ slots u, row x = W →
    x ∈ p.withdraw u c ∧ x ∈ p.withdraw u c') : c = c' := by
  by_contra n
  have f (J) (j : J ∈ R) (k : ∃ x ∈ J.biUnion duo, row x = W) :
      c ≠ rare J ∧ c' ≠ rare J := by
    obtain ⟨x,i,r⟩ := k
    obtain ⟨u,t,q⟩ := mem_biUnion.mp i
    have d := ((p.choice _ j).2 _ t).inside q
    obtain ⟨a,b⟩ := h u (mem_biUnion.mpr ⟨_,j,t⟩) _ d r
    exact (p.twice j t n a b).2
  obtain ⟨J,j,J',k,d,r,v⟩ := p.varied _ w s
  have z : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a ≠ c ∧ b ≠ c → a ≠ d ∧ b ≠ d → False := by
    decide
  exact z _ _ _ _ n d (f _ j r) (f _ k v)

end Sauer.Anchors
