import AnclProtected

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
/-- Simultaneous solution on all unpaired complete components, for arbitrary
colors assigned to the marks. The last line is the three-cover budget. -/
structure LiveSolution (M F : Family α) (L : Finset ι) (slots : ι → Finset β)
    (row face : β → Finset α) (links : ι → Family α) (demand : Finset α → Fin 3)
    (omitAt : ι → Fin 3 → Finset β) (buy : Fin 3 → Family α)
    (release guardRows : Family α) : Prop where
  inside : ∀ u ∈ L, ∀ c, omitAt u c ⊆ slots u
  once : ∀ u ∈ L, ∀ c c' x, x ∈ omitAt u c → x ∈ omitAt u c' →
    c = c' ∨ (marks M F (row x)).Nonempty
  double : ∀ u ∈ L, ∀ c, ∀ x ∈ omitAt u c, ∀ y ∈ omitAt u c, x ≠ y →
    Direct M F row face (slots u) ∧ Present (slots u) face (links u) ∧
      ∃ S ∈ buy c, S ⊆ face x ∪ face y
  triples : ∀ c, ∀ S ∈ buy c, S.card = 3
  repaid : ∀ W ∈ release, Repaid M F W (buy (demand W)) ∧ ∃ u ∈ L, ∃ x ∈ slots u,
    row x = W ∧ x ∉ omitAt u (demand W)
  secured : ∀ W ∈ guardRows, W ∈ M ∧ marks M F W = ∅ ∧ ∃ u ∈ L, ∃ x ∈ slots u,
    row x = W ∧ ∀ c, x ∉ omitAt u c
  total : 4 * L.card + (∑ c, (buy c).card) ≤
    (∑ u ∈ L, ∑ c, (omitAt u c).card) + release.card + guardRows.card

theorem Dispatch.solution (p : Dispatch M F L slots row face links chosen common target job origin x₀ y₀)
    (m : MaximalSize F M) (sz : Uniform 4 F) (hk : HallAssignment M F L slots row chosen common target job keep)
    (oo : ∀ u ∈ L, p.Local keep demand u (omitAt u)) :
    LiveSolution M F L slots row face links demand omitAt (p.collect demand)
      (L.biUnion p.releaseRows) (p.guarded keep) := by
  refine ⟨fun _ h => (oo _ h).shape.inside,fun _ h => (oo _ h).shape.once,?_,
    fun _ _ h => p.three h,fun _ h => p.released_row oo h,
    fun _ h => p.protected_row m sz hk oo h,p.local_count m sz hk oo⟩
  intro u l c x i y j d
  obtain ⟨n,t⟩ := (oo _ l).shape.double c x i y j d
  obtain ⟨a,b⟩ := (p.entry _ l).ordinary n
  exact ⟨a,b,t⟩

theorem live_solution [Nonempty β] (m : MaximalSize F M) (sz : Uniform 4 F)
    (s : ∀ u ∈ L, LiveEntry M F row face (slots u) (links u))
    (l : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → Apart (links u) (links v))
    (k : OnePattern M F L slots row face links) (demand : Finset α → Fin 3) :
    ∃ omitAt buy release guardRows, LiveSolution M F L slots row face links demand omitAt buy release guardRows := by
  obtain ⟨chosen,common,target,b⟩ := board_of_entries m sz s l k
  obtain ⟨job,origin,x₀,y₀,p⟩ := b.dispatch m sz
  obtain ⟨keep,hk⟩ := p.hall m
  choose! omitAt h using fun u (q : u ∈ L) => p.local_all (demand := demand) m sz hk q
  exact ⟨_,_,_,_,p.solution m sz hk h⟩

end Sauer.Anchors
