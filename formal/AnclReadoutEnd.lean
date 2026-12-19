import AnclReadout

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
theorem normal_reverse (l : Normal M F w T p q) : Normal M F w T q p :=
  ⟨l.1,l.2.1,duo_swap l.2.2⟩

theorem read_direct (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F)
    (a : Positions M F atRow faceOf Q) (i : p ∈ Q) (j : q ∈ Q)
    (e : T ∈ listed M F w Q) (z : contacts M T = {p.1,q.1}) : Normal M F w T p q := by
  obtain ⟨x,l,y,k,g,t⟩ := listed_tips b m sz e
  rcases t with ⟨t,f,n⟩|⟨U,P,_,f,z'⟩
  · rcases at_one a i j z l g with rfl|rfl <;> rcases at_one a i j z k f with rfl|rfl
    · exact (n rfl).elim
    · exact t
    · exact normal_reverse t
    exact (n rfl).elim
  have := short_two a i j z f
  omega

theorem read_aux (b : Sound M F w) (m : MaximalSize F M) (sz : Uniform 4 F)
    (a : Positions M F atRow faceOf Q) (i : p ∈ Q)
    (e : T ∈ listed M F w Q) (z : contacts M T = {p.1,N})
    (n : (marks M F N).card = 4) :
    ∃ q ∈ Q, ∃ P, Trail w N T P p q := by
  have diff (x) (l : x ∈ Q) : x.1 ≠ N := by
    intro g
    have d : (marks M F x.1).card ≤ 1 := a.short _ l
    rw [g] at d
    omega
  have atP (x) (l : x ∈ Q) (g : x.1 ∈ contacts M T) : x = p := by
    rw [z,mem_insert,mem_singleton] at g
    exact a.distinct l i (g.resolve_right (diff _ l))
  obtain ⟨x,l,y,k,g,t⟩ := listed_tips b m sz e
  obtain rfl := atP x l g
  rcases t with ⟨_,f,r⟩|⟨U,P,a',f,z'⟩
  · exact (r (congrArg Prod.fst (atP _ k f).symm)).elim
  rw [z,mem_insert,mem_singleton] at f
  rcases f with rfl|rfl
  · have d : (marks M F x.1).card ≤ 1 := a.short _ l
    omega
  exact ⟨_,k,P,a'⟩

end Sauer.Anchors
