import AnclExactRows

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
variable {G₁ G₂ : Finset α}
theorem CleanEntry.at_record (a : Bounds M F) (b : Sound M F w) (r : CleanEntry M F w Q)
    (i : p ∈ Q) (f : Repeated M F w U p)
    (j : T ∈ page M F w.s U) (t : send w.s T = p) :
    Connector M F (atRow p) U T ∧ faceOf p ⊆ T := by
  obtain ⟨o,n⟩ := b.panel.beam (on_page.mp j).2 t
  obtain ⟨z,_,d,h,_,l⟩ := b.panel.recipient (on_page.mp j).2
  exact ⟨connector_of_two (page_overlap j) (r.exact_aux _ i _ f _ j t)
    (supply_contact a.maximum a.uniform o) (hole_contact a.maximum a.uniform z (mark_sub h) l) n,
    supported_face (r.free _ i) o.2⟩

theorem CleanEntry.auxiliary (a : Bounds M F) (b : Sound M F w) (v : Full M F w Q) (r : CleanEntry M F w Q)
    (i : p ∈ Q) (f : Repeated M F w U p) :
    ∃ p U T P, Auxiliary M F atRow faceOf Q p U T P := by
  obtain ⟨T,j,P,k,n,l,d⟩ := id f
  obtain ⟨t,e⟩ := r.at_record a b i f j l
  obtain ⟨z,x⟩ := r.at_record a b i f k d
  exact ⟨p,U,T,P,r.positions a b v,i,t.flip.left.1,(on_page.mp j).1,n,t,z,e,x⟩

theorem CleanEntry.shape (a : Bounds M F) (b : Sound M F w) (v : Full M F w Q) (r : CleanEntry M F w Q) :
    Direct M F atRow faceOf Q ∨ ∃ p U T P, Auxiliary M F atRow faceOf Q p U T P := by
  by_cases f : NoTrail w Q
  · exact .inl (r.normal a b v f)
  unfold NoTrail at f
  push Not at f
  obtain ⟨p,i,q,j,U,T,P,g⟩ := f
  right
  rcases r.pattern p i q j U T P g with d|d
  · exact r.auxiliary a b v i d
  exact r.auxiliary a b v j d

theorem clean_cover (a : Bounds M F) (b : Sound M F w) (r : ∀ Q, Full M F w Q → CleanEntry M F w Q) : Desired F M 3 :=
  after_classification a b fun _ v => (r _ v).shape a b v

end Sauer.Anchors
