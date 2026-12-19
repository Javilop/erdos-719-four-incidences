import AnclAssignPaid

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
theorem Board.many (p : Board M F L slots row face links chosen common target)
    (l : u ∈ L) (n : (common u).Nonempty) :
    Direct M F row face (slots u) ∧ Present (slots u) face (links u) ∧
      3 ≤ (spotted M F row (slots u)).card := by
  obtain ⟨a,b⟩ := (p.entry _ l).ordinaryFace n
  obtain ⟨d,h⟩ := (p.entry _ l).ordinary a
  exact ⟨d,h,b⟩

theorem Board.separate (p : Board M F L slots row face links chosen common target)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (l : u ∈ L) (r : v ∈ L) (n : u ≠ v)
    (a : (common u).Nonempty) (b : (common v).Nonempty) :
    Disjoint ((spotted M F row (slots u)).image row)
      ((spotted M F row (slots v)).image row) := by
  obtain ⟨g,i,t⟩ := p.many l a
  obtain ⟨h,j,k⟩ := p.many r b
  exact disjoint_positions g h m sz (p.live _ l _ r n) i j t k

theorem Dispatch.not_companion (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (l : u ∈ L) (n : (common u).Nonempty) (i : x ∈ spotted M F row (slots u))
    (r : v ∈ usePart (thinPart M F L slots row target) job .companion) : row x ≠ row (x₀ v) := by
  intro t
  obtain ⟨_,_,_,_,a⟩ := p.of_companion r
  obtain ⟨_,s,d,P,f,o,_⟩ := ((p.entry _ l).release n).2 x i
  rw [← t] at a
  have k : u ≠ v := by
    rintro rfl
    have low := (p.many l n).2.2
    have up := (mem_thin.mp (mem_use.mp r).1).2.2
    omega
  exact a.no_free d o f m sz (p.live _ l _ (in_live r) k)

/-- All marked rows of live lateral components, together with the
one chosen row of each companion, form pairwise disjoint sets. -/
def cuts (M F : Family α) (slots : ι → Finset β) (row : β → Finset α)
    (common : ι → Finset α) (C : Finset ι) (x₀ : ι → β) (u : ι) : Family α := by
  classical
  exact if (common u).Nonempty then (spotted M F row (slots u)).image row
    else if u ∈ C then {row (x₀ u)} else ∅

end Sauer.Anchors
