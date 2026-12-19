import AnclArrival

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {α : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B W G E : Finset α}
variable {p q l n u v r y x : Slot α} {s : Panel α} {w : Loom α}
variable {Q : Finset (Slot α)} {ρ : Finset α → Finset α → Prop}
variable {τ : Routing α}
def newLoom (w : Loom α) (T : Finset α) (p r : Slot α) (τ : Routing α) : Loom α :=
  ⟨revise w.s T p r,w.h,τ⟩

theorem revised_normal (n : r ∈ slots M F → r = y)
    (e : Normal M F (newLoom w T p r τ) A x v) :
    Permitted M F w T p y x v := by
  by_cases t : A = T
  · subst A
    simp only [Normal,newLoom,revised] at e
    exact .inr (n e.2.1 ▸ e.2.2)
  exact .inl ⟨A,.inr (.inl (by simpa only [Normal,newLoom,unrevised _ _ _ t] using e)),t⟩

theorem change_loom (a : Bounds M F) (b : Sound M F w) (g : Full M F w Q)
    (u : Choice M F T p r) (l : p ∈ Q) (o : r ∉ Q)
    (apart : (w.s T).2.1 ≠ r.1) (k : Quiet M F w T) (off : T ∉ M) :
    ∃ w' : Loom α, Sound M F w' ∧ ∃ y ∉ Q,
      ∀ i j, Wire M F w' i j → Permitted M F w T p y i j := by
  obtain ⟨y,h,n,f⟩ := single_recipient a b g u l o apart k
  unfold Admits at f
  choose τ v d using f
  refine ⟨newLoom w T p r τ,⟨revise_sound b u,b.heads,v⟩,y,h,?_⟩
  rintro i j ⟨A,e|e|⟨U,B,t,rfl,rfl⟩⟩
  · exact .inl ⟨A,.inl e,fun q => off (q ▸ e.1.1)⟩
  · exact revised_normal n e
  exact d U A B t

theorem permitted_swap (b : Sound M F w) (a : Bounds M F) (g : Full M F w Q)
    (z : Best M F w) (e : Tie M F w T p q) (i : p ∈ Q) (j : q ∈ Q)
    {w' : Loom α} (b' : Sound M F w') (o : y ∉ Q)
    (h : ∀ i j, Wire M F w' i j → Permitted M F w T p y i j) : False := by
  have n := e.different b
  have lost : ¬ Wire M F w' p q := by
    intro f
    rcases h p q f with ⟨A,m,t⟩|⟨_,r⟩|⟨r,_⟩
    · exact t (g.no_double b a i m e)
    · exact o (r ▸ j)
    exact o (r ▸ i)
  have f : NewEdges M F w w' p y p y := by
    intro x v t
    rcases h x v t with ⟨A,r,_⟩|r
    · exact .inl ⟨A,r⟩
    exact .inr (.inl r)
  exact z.swap g b a b' i j n lost f i i (fun _ => rfl)

end Sauer.Anchors
