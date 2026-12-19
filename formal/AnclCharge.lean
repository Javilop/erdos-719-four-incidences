import AnclLocalEnd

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
/-- Charging a released mark requires the actual private member, its uniqueness,
and a purchased triple in the color of that mark. -/
def Repaid (M F : Family α) (W : Finset α) (X : Family α) : Prop :=
  W ∈ M ∧ (marks M F W).card = 1 ∧ ∃ P, Private M F W P ∧
    (∀ T, Private M F W T → T = P) ∧ ∃ S ∈ X, S ⊆ P

theorem Dispatch.repaid (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (l : u ∈ L) (t : W ∈ p.releaseRows u) :
    Repaid M F W (p.collect demand (demand W)) := by
  let e := p.entry _ l
  have one (x) (i : x ∈ spotted M F row (slots u)) : (marks M F (row x)).card = 1 := by
    have low := card_pos.mpr (mem_spotted.mp i).2
    exact Nat.le_antisymm (e.short _ (mem_spotted.mp i).1) low
  unfold releaseRows cuts at t
  split at t
  · rename_i n
    obtain ⟨x,i,rfl⟩ := mem_image.mp t
    obtain ⟨_,_,_,P,j,_,g,ss⟩ := (e.release n).2 _ i
    exact ⟨e.member _ (mem_spotted.mp i).1,one _ i,P,j,g,_,p.receipt l n i,ss⟩
  split at t
  · rename_i b
    obtain rfl := mem_singleton.mp t
    obtain ⟨_,i,_,_,f⟩ := p.of_companion b
    have s := f.payload.2.2.2.2
    obtain ⟨_,_,_,_,_,_,_,q⟩ := f
    obtain ⟨P,j,_,g⟩ := q.privateAt
    exact ⟨e.member _ (mem_spotted.mp i).1,one _ i,P,j,g,_,p.companion_receipt b,s P j⟩
  exact (notMem_empty _ t).elim

abbrev Dispatch.guarded (_p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (keep : ι → β) :=
  (reserves M F L slots row common target).image (fun u => row (chosen u)) ∪
    (usePart (thinPart M F L slots row target) job .hall).image (fun u => row (keep u))

theorem Dispatch.guard_count (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀) (m : MaximalSize F M)
    (sz : Uniform 4 F) (hk : HallAssignment M F L slots row chosen common target job keep) :
    (p.guarded keep).card = (reserves M F L slots row common target).card + (usePart (thinPart M F L slots row target) job .hall).card := by
  have sep : Disjoint ((reserves M F L slots row common target).image (fun u => row (chosen u)))
      ((usePart (thinPart M F L slots row target) job .hall).image (fun u => row (keep u))) := by
    apply disjoint_left.mpr
    intro W d f
    obtain ⟨v,j,rfl⟩ := mem_image.mp d
    obtain ⟨u,i,g⟩ := mem_image.mp f
    exact (hk.held _ i).2.2 _ j g
  unfold guarded
  rw [card_union_of_disjoint sep,card_image_of_injOn (p.distinct_rows m sz),
    card_image_of_injOn hk.distinct]

end Sauer.Anchors
