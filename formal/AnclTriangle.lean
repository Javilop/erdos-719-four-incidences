import AnclPairLaw

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α}

/-- Three positions are lateral with one common tip or form one of
the two directed cycles on their indices. -/
def Triangle (a b c d s e t f r : α) : Prop :=
  (d = a ∧ e = b ∧ f = c ∧ s = t ∧ t = r) ∨
    (d ≠ a ∧ e ≠ b ∧ f ≠ c ∧
      ((s = b ∧ t = c ∧ r = a) ∨ (s = c ∧ t = a ∧ r = b)))

omit [DecidableEq α] in
theorem triangle_law {c a' b' c' : α}
    (ab : a ≠ b ∧ a ≠ b' ∧ a' ≠ b ∧ a' ≠ b')
    (bc : b ≠ c ∧ b ≠ c' ∧ b' ≠ c ∧ b' ≠ c')
    (ca : c ≠ a ∧ c ≠ a' ∧ c' ≠ a ∧ c' ≠ a')
    (u : PairLaw a a' b b' d s e t)
    (v : PairLaw b b' c c' e t f r)
    (w : PairLaw c c' a a' f r d s) :
    Triangle a b c d s e t f r := by
  unfold PairLaw at u v w
  unfold Triangle
  rcases u with h|h|h|h <;> grind

theorem Wing.triangle (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    Triangle (i x) (i y) (i z) d s e t f r :=
  triangle_law (q.disjoint m sz p.here h.here xy) (q.disjoint m sz h.here g.here yz)
    (q.disjoint m sz g.here p.here zx) (p.law h q m sz xy) (h.law g q m sz yz)
    (g.law p q m sz zx)

theorem Wing.one (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (u : Private M F (row x) T) : T = P := by
  obtain ⟨k,l,w⟩ := Sauer.Exchanges.Triples.outside m sz (q.member _ p.here) u.mem u.out u.hit
  have n : k = d := card_le_one.mp (q.short _ p.here) _
    (marked.mpr ⟨w.hole,_,u,w.not_hole⟩) _
    (marked.mpr ⟨p.owner.hole,_,p.privateAt,p.owner.not_hole⟩)
  subst k
  have z' : Wing M F row Q x T d l := ⟨p.here,u,w⟩
  have a1 := p.triangle h g q m sz xy yz zx
  have a2 := z'.triangle h g q m sz xy yz zx
  have neq := (q.disjoint m sz z'.here g.here zx.symm).1
  have eq : l = s := by unfold Triangle at a1 a2;grind
  rw [w.eq,p.owner.eq,eq]

theorem Wing.four (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    {k l : α} (o : Wing M F row Q w T k l) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :
    d = i x ∧ e = i y ∧ f = i z ∧ k = i w ∧ s = t ∧ t = r ∧ r = l := by
  have a1 := p.triangle h g q m sz xy yz zx
  have a2 := p.triangle h o q m sz xy wy.symm wx
  have a3 := p.triangle g o q m sz zx.symm wz.symm wx
  have l1 := (q.disjoint m sz o.here g.here wz).1
  have l2 := (q.disjoint m sz o.here h.here wy).1
  have l3 := (q.disjoint m sz h.here g.here yz).1
  unfold Triangle at a1 a2 a3
  grind

end Sauer.Anchors
