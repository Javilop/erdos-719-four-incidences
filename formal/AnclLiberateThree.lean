import AnclLiberate
import AnclPrepare

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {J : Finset α} {k l z' : α} {r : α → β} {wing : α → Finset α} {gap peak : α → α}
variable {X X' : Family α}
open Sauer.Products
variable {S : Finset α}
/-- The selected four-set, its common face (if any), and the
private replacements at all marked positions are kept in one
statement so that later assignments may use the same choice. -/
def Releasable (M F : Family α) (row : β → Finset α) (Q : Finset β)
    (S : Finset α) (X : Family α) : Prop :=
  S.Nonempty → S.card = 3 ∧ ∀ x ∈ spotted M F row Q, Released M F (row x) S X

theorem Taper.locate (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : x ∈ Q) (v : x ≠ w) :
    i x ∈ J ∧ row x = bar B (i x) (j (r (i x))) := by
  have t := q.listed _ u v
  have n : x = r (i x) := by
    by_contra f
    exact (q.disjoint m sz (q.here t) u (Ne.symm f)).1 (q.index _ t)
  exact ⟨t,(congrArg row n).trans (q.row_at t)⟩

theorem Taper.release_all (q : Taper M F row face Q w B i j J r wing gap peak)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (p : Reservation M F (row w) B J (i w) (j w) (j ∘ r) wing S X) :
    Releasable M F row Q S X := by
  intro l
  obtain ⟨a,g,rfl⟩ := p.lateral l
  refine ⟨g.triple,?_⟩
  intro x t
  obtain ⟨u,n⟩ := mem_spotted.mp t
  have v : x ≠ w := by
    rintro rfl
    rw [p.empty] at n
    exact not_nonempty_empty n
  obtain ⟨b,h⟩ := q.locate m sz u v
  rw [h]
  exact p.release l b

theorem Direct.three (p : Direct M F row face Q)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (c : Present Q face X) (h : (spotted M F row Q).card = 3) :
    ∃ w ∈ Q, ∃ S, Held M F (row w) S ∅ X ∧ Releasable M F row Q S X ∧
      ∀ x ∈ Q, x ≠ w → x ∈ spotted M F row Q := by
  obtain ⟨w,u,⟨_,r⟩,k⟩ := p.unique_hold m sz c h
  obtain ⟨B,i,j,g⟩ := p.spokes m sz
  obtain ⟨J,r',wing,gap,peak,o⟩ := g.taper m sz u
    (fun _ z f => (mem_spotted.mp (k _ z f)).2)
  obtain ⟨S,t⟩ := o.reserve m sz c (r.empty m sz) h.ge
  exact ⟨w,u,S,.inl ⟨rfl,_,_,_,_,_,_,t⟩,o.release_all m sz t,k⟩

end Sauer.Anchors
