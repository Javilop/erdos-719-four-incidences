import AnclClosing

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products Sauer.FourUse
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {M F X Y K L C : Family α} {U T N D P H A B W S : Finset α}
variable {d e a b y z : α} {p q : Slot α} {s : Panel α} {c c' : Fin 3}
variable {V Q J : Finset (Slot α)} {Adj : Slot α → Slot α → Prop}
variable {links : Finset (Slot α) → Family α}
variable {allowed : Finset (Slot α) → Finset α → Slot α → Slot α → Prop}
variable {O : Fin 3 → Finset (Slot α)} {guardRows : Family α} {buy : Fin 3 → Family α}
variable {f : Finset α → Fin 3 → Finset α} {u : Finset α → Fin 3 → Family α}
variable {G E : Finset α} {l n : Slot α} {w : Loom α} {k : ℕ}
theorem Connector.overlap_mem (e : Connector M F U N T) (n : U ≠ N) :
    T ∈ overlap F M := by
  refine mem_overlap.mpr ⟨e.member,e.outside,?_⟩
  intro W i k
  have x := e.left
  have y := e.flip.left
  exact n ((k.only U x.1 x.2).trans (k.only N y.1 y.2).symm)

theorem tied_face (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) (v : Clique (slots M F) (Wire M F w) Q)
    (h : Positions M F atRow faceOf Q) (i : p ∈ Q) (a : T ∈ overlap F M)
    (e : faceOf p ⊆ T) : T ∈ listed M F w Q := by
  obtain ⟨d,k,_,g⟩ := h.fresh _ i
  have z : d ∈ p.2 := by
    by_contra n
    have r : d ∈ faceOf p := mem_sdiff.mpr ⟨k,n⟩
    exact notMem_erase _ _ (g ▸ r)
  have f : T ∈ budget M F p := debit.mpr ⟨d,z,entry.mpr ⟨a,g ▸ e⟩⟩
  obtain ⟨_,u⟩ := full_star b m sz bound v i
  obtain ⟨q,j,_,t⟩ := u T (added_to_budget f)
  exact on_listed.mpr ⟨a,p,i,q,j,t⟩

theorem entry_of_shape (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) (v : Clique (slots M F) (Wire M F w) Q)
    (s : Direct M F atRow faceOf Q ∨ ∃ p U T P, Auxiliary M F atRow faceOf Q p U T P) :
    LiveEntry M F atRow faceOf Q (listed M F w Q) := by
  rcases s with h|⟨p,U,T,P,h⟩
  · refine .inl ⟨h,?_⟩
    intro x i y j d
    have k := h.link _ i _ j d
    exact tied_face b m sz bound v h.toPositions i
      (k.overlap_mem (fun e => d (h.distinct i j e))) subset_union_left
  have n : atRow p ≠ U := by
    intro e
    have z := h.short _ h.here
    rw [e,h.four] at z
    omega
  exact .inr ⟨p,U,T,tied_face b m sz bound v h.toPositions h.here
    (h.first.overlap_mem n) h.atFirst,P,tied_face b m sz bound v h.toPositions h.here
    (h.second.overlap_mem n) h.atSecond,h⟩

/-- Only the local dichotomy is needed from the minimizing construction. -/
theorem classified_cover (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M)
    (r : ∀ Q, Clique (slots M F) (Wire M F w) Q →
      Direct M F atRow faceOf Q ∨ ∃ p U T P, Auxiliary M F atRow faceOf Q p U T P) : Desired F M 3 :=
  wired_cover b m sz bound fun _ v => entry_of_shape b m sz bound v (r _ v)

end Sauer.Anchors
