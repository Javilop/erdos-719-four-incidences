import AnclArrow

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}
variable {step pigment : α → α}
open Sauer.Products

variable {B' I' : Finset α} {e' d' x' : α} {tail' step' pigment' : α → α}
variable {wing' : α → Finset α}
variable {S S' : Finset α}
variable {h h' u' : α}
variable {X X' : Family α}
/-- The lateral case supplies an arm avoiding any one prescribed
complementary point. This is the only use of a second choice. -/
def FreeArms (M F : Family α) (W : Finset α) (X : Family α) (a x : α) : Prop :=
  ∀ s, ∃ B h u, Arm M F W B a x h u ∧ bar B a h ∈ X ∧ u ≠ s

def Directed (M F : Family α) (W : Finset α) (X : Family α) (a x : α) : Prop :=
  ∃ R C H s, Arrow M F W R C H a x s ∧ C ∈ X

/-- The data supplied at a marked position of a live ordinary
complete component with at least three marked positions. -/
structure Hub (M F : Family α) (W : Finset α) (X : Family α) (a x : α) : Prop where
  mark : ∃ P, Private M F W P ∧ Owner W P a x ∧ ∀ T, Private M F W T → T = P
  alternatives : FreeArms M F W X a x ∨ Directed M F W X a x

theorem same_private (p : Owner W P a x) (q : Owner W P b y) : a = b ∧ x = y := by
  refine ⟨?_,(q.mem.mp p.fresh).resolve_right (fun k => p.new k.2)⟩
  by_contra n
  exact p.not_hole (q.mem.mpr (.inr ⟨n,p.hole⟩))

theorem Hub.same (p : Hub M F W X a x) (q : Hub M F W X' b y) : a = b ∧ x = y := by
  obtain ⟨A,_,o,k⟩ := p.mark
  obtain ⟨B,h,r,_⟩ := q.mark
  rw [k B h] at r
  exact same_private o r

theorem FreeArms.no_arm (p : FreeArms M F W X a x)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart X X')
    (q : Arm M F W B a x h u) (k : bar B a h ∈ X') : False := by
  obtain ⟨A,i,v,t,r,n⟩ := p u
  exact n (t.coincide q m sz (z _ r _ k))

theorem FreeArms.no_arrow (p : FreeArms M F W X a x) (q : Directed M F W X' a x)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart X X') : False := by
  obtain ⟨R,C,H,s,a₀,k⟩ := q
  obtain ⟨A,i,v,t,r,n⟩ := p s
  exact n (t.follow a₀ m sz (z _ r _ k)).symm

theorem Hub.disjoint (p : Hub M F W X a x) (q : Hub M F W X' b y)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Apart X X') : False := by
  obtain ⟨rfl,rfl⟩ := p.same q
  rcases p.alternatives with h|h <;> rcases q.alternatives with g|g
  · obtain ⟨B,h',u,j,k,_⟩ := g x
    exact h.no_arm m sz z j k
  · exact h.no_arrow g m sz z
  · exact g.no_arrow h m sz (fun _ u _ v f => z _ v _ u f.symm)
  obtain ⟨R,C,H,s,u,t⟩ := h
  obtain ⟨N,Y,P,l,v,r⟩ := g
  exact z _ t _ r (u.meet v m sz)

end Sauer.Anchors
