import AnclMerge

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
theorem Tandem.join_result (p : Tandem M K slots links row allowed R duo a₀ rare colour dropOne)
    (s : LiveSolution M F (live K R) slots row face links demand omitAt buy release guardRows) :
    Joint M F K slots row face links allowed demand (p.joinOmit omitAt) (p.joinBuy buy)
      release guardRows := by
  refine ⟨?_,?_,?_,?_,?_,p.join_total s,?_⟩
  · intro u i c
    by_cases h : u ∈ R.biUnion id
    · rw [p.used h]
      exact p.inside h _
    have l : u ∈ live K R := mem_sdiff.mpr ⟨i,h⟩
    rw [p.untouched l]
    exact s.inside _ l _
  · intro u i c x j y t n
    by_cases h : u ∈ R.biUnion id
    · rw [p.used h] at j t
      obtain ⟨C,d,⟨S,e,f⟩,g⟩ := p.double h j t n
      exact .inr ⟨_,d,⟨S,mem_union_right _ e,f⟩,g⟩
    have l : u ∈ live K R := mem_sdiff.mpr ⟨i,h⟩
    rw [p.untouched l] at j t
    obtain ⟨d,r,S,e,f⟩ := s.double _ l _ _ j _ t n
    exact .inl ⟨d,r,_,mem_union_left _ e,f⟩
  · intro c S t
    exact (mem_union.mp t).elim (s.triples c S) (fun d => p.triples d)
  · intro W t
    obtain ⟨⟨m,e,P,k,g,S,d,f⟩,u,l,x,i,r,h⟩ := s.repaid _ t
    refine ⟨⟨m,e,_,k,g,_,mem_union_left _ d,f⟩,u,(mem_sdiff.mp l).1,x,i,r,?_⟩
    rw [p.untouched l]
    exact h
  · intro W t
    obtain ⟨m,e,u,l,x,i,r,h⟩ := s.secured _ t
    refine ⟨m,e,u,(mem_sdiff.mp l).1,x,i,r,?_⟩
    intro c
    rw [p.untouched l]
    exact h _
  exact fun _ w e _ t f l _ _ h => p.join_once s w e t f l h

theorem LiveEntry.positions (s : LiveEntry M F row face Q X) : Positions M F row face Q := by
  rcases s with ⟨v,_⟩|⟨_,_,_,_,_,_,v⟩
  · exact v.toPositions
  exact v.toPositions

theorem joint_solution [Nonempty β] (m : MaximalSize F M) (sz : Uniform 4 F)
    (s : ∀ u ∈ K, LiveEntry M F row face (slots u) (links u))
    (k : OnePattern M F K slots row face links)
    (a : Authorized K slots links allowed) (demand : Finset α → Fin 3) :
    ∃ omitAt buy release guardRows, Joint M F K slots row face links allowed demand omitAt buy release guardRows := by
  obtain ⟨R,p,l⟩ := maximal_pairs K links
  obtain ⟨duo,a₀,rare,colour,dropOne,t⟩ := p.prepare a (fun _ i => (s _ i).positions)
  have ss : live K R ⊆ K := sdiff_subset
  have kk : OnePattern M F (live K R) slots row face links :=
    fun u i v j => k u (ss i) v (ss j)
  obtain ⟨omitAt,buy,release,guardRows,w⟩ :=
    live_solution m sz (fun _ i => s _ (ss i)) l kk demand
  exact ⟨_,_,_,_,t.join_result w⟩

end Sauer.Anchors
