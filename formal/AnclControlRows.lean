import AnclBoard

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
/-- The outstanding entries have at most two marked positions
and a direct connector on every pair. -/
def Thin (M F : Family α) (slots : ι → Finset β) (row : β → Finset α)
    (target : ι → Finset α) (u : ι) : Prop :=
  target u = ∅ ∧ (spotted M F row (slots u)).card ≤ 2

theorem Board.thin (p : Board M F L slots row face links chosen common target)
    (l : u ∈ L) (t : Thin M F slots row target u) :
    Direct M F row face (slots u) ∧ Present (slots u) face (links u) :=
  (p.entry _ l).ordinary t.1

theorem Board.distinguish (_p : Board M F L slots row face links chosen common target)
    (_l : u ∈ L) (t : Thin M F slots row target u) (k : v ∈ reserves M F L slots row common target) : u ≠ v := by
  rintro rfl
  rcases (mem_reserves.mp k).2.1 with h|h
  · exact h.ne_empty t.1
  have := t.2
  omega

theorem Board.occupy (p : Board M F L slots row face links chosen common target)
    (l : u ∈ reserves M F L slots row common target) :
    Held M F (row (chosen u)) (common u) (target u) (links u) :=
  (p.entry _ (mem_reserves.mp l).1).reserve (mem_reserves.mp l).2.1

theorem Board.distinct_rows (p : Board M F L slots row face links chosen common target)
    (m : MaximalSize F M) (sz : Uniform 4 F) :
    Set.InjOn (fun u => row (chosen u)) (reserves M F L slots row common target) := by
  intro u l v r t
  by_contra n
  obtain ⟨h,_,k⟩ := mem_reserves.mp l
  have g := (mem_reserves.mp r).1
  exact (p.occupy l).distinct (p.occupy r) m sz (p.live u h v g n)
    (fun s => k s v g n) (p.distinct u h v g n) t

theorem Board.at_hold (p : Board M F L slots row face links chosen common target)
    (l : u ∈ reserves M F L slots row common target) (e : row x = row (chosen u)) :
    Held M F (row x) (common u) (target u) (links u) := by
  rw [e]
  exact p.occupy l

end Sauer.Anchors
