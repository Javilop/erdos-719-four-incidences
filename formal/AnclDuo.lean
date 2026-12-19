import AnclPair
import AnclLive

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
/-- For an ordinary quartet, the two positions of a connector are its
endpoints. In an auxiliary quartet they are the repeated variable and
one of its two partners. The application supplies this relation. -/
def Authorized (K : Finset ι) (slots : ι → Finset β) (links : ι → Family α)
    (allowed : ι → Finset α → β → β → Prop) : Prop :=
  ∀ u ∈ K, ∀ C ∈ links u, C.card = 4 ∧
    ∃ x ∈ slots u, ∃ y ∈ slots u, x ≠ y ∧ allowed u C x y

structure ChoiceAt (slots : ι → Finset β) (links : ι → Family α)
    (allowed : ι → Finset α → β → β → Prop) (u : ι)
    (S : Finset α) (Y : Finset β) : Prop where
  inside : Y ⊆ slots u
  size : Y.card = 2
  paid : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∃ C ∈ links u,
    S ⊆ C ∧ (allowed u C x y ∨ allowed u C y x)

omit [DecidableEq α] in
theorem Authorized.pick (a : Authorized K slots links allowed) (h : u ∈ K)
    (j : C ∈ links u) (k : S ⊆ C) : ∃ Y, ChoiceAt slots links allowed u S Y := by
  obtain ⟨_,x,t,y,r,n,g⟩ := a _ h _ j
  refine ⟨{x,y},insert_subset t (singleton_subset_iff.mpr r),by simp [n],?_⟩
  intro z b w d e
  refine ⟨C,j,k,?_⟩
  simp only [mem_insert,mem_singleton] at b d
  grind

theorem Pairing.select (p : Pairing K links R) (a : Authorized K slots links allowed) (j : J ∈ R) :
    ∃ S, S.card = 3 ∧ ∀ u ∈ J, ∃ Y, ChoiceAt slots links allowed u S Y := by
  obtain ⟨u,i,v,k,_,rfl,C,c,D,d,t⟩ := p.valid _ j
  obtain ⟨S,h,ss,tt⟩ := t.common (k := 3) (a _ i _ c).1
  refine ⟨S,h,?_⟩
  intro z f
  simp only [mem_insert,mem_singleton] at f
  rcases f with rfl|rfl
  · exact a.pick i c ss
  exact a.pick k d tt

theorem Pairing.choices (p : Pairing K links R) (a : Authorized K slots links allowed) :
    ∃ (a₀ : Finset ι → Finset α) (duo : ι → Finset β), ∀ J ∈ R, (a₀ J).card = 3 ∧ ∀ u ∈ J,
      ChoiceAt slots links allowed u (a₀ J) (duo u) := by
  choose! a₀ sz t using fun J (j : J ∈ R) => p.select a j
  have pick (u) : ∃ Y, ∀ J ∈ R, u ∈ J → ChoiceAt slots links allowed u (a₀ J) Y := by
    by_cases h : ∃ J ∈ R, u ∈ J
    · obtain ⟨J,j,k⟩ := h
      obtain ⟨Y,b⟩ := t _ j _ k
      refine ⟨Y,?_⟩
      intro H v f
      have g : J = H := by
        by_contra n
        exact disjoint_left.mp (p.sep _ j _ v n) k f
      exact g ▸ b
    exact ⟨∅,fun _ j k => (h ⟨_,j,k⟩).elim⟩
  choose duo b using pick
  exact ⟨a₀,duo,fun _ j => ⟨sz _ j,fun _ k => b _ _ j k⟩⟩

end Sauer.Anchors
