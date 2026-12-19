import AnclActiveTwo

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
theorem Held.origin (p : Held M F U (insert a B) N X) (k : a ∉ U) (t : B ⊆ U) :
    ∃ I e d tail wing, Reservation M F U B I e d tail wing (insert a B) X ∧
      Slope M F U B I e d tail wing a := by
  rcases p with ⟨_,A,I,e,d,tail,wing,q⟩|⟨o,_⟩
  · obtain ⟨s,h,eq⟩ := q.lateral (insert_nonempty _ _)
    have j : a ∈ insert s A := eq ▸ mem_insert_self a B
    have r := (mem_insert.mp j).resolve_right (fun v => k (h.core v))
    subst s
    have g : B = A := by
      have n : a ∉ B := fun l => k (t l)
      have x := congrArg (fun S : Finset α => S.erase a) eq
      simpa only [erase_insert n,erase_insert h.off] using x
    subst A
    exact ⟨_,_,_,_,_,q,h⟩
  exact (not_nonempty_empty (o ▸ insert_nonempty a B)).elim

/-- The companion and the reserved source use different faces at
their common E row. -/
theorem Wing.origin (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (xy : x ≠ y)
    (n : w ≠ x) (v : w ≠ y) (r : Held M F (row w) S N X)
    (z : Apart X X') (present : Present Q face X')
    (f : ¬exposes S (face w ∪ face x)) (g : ¬exposes S (face w ∪ face y)) :
    ∃ J e' d' tail wing,
      Reservation M F (row w) B J e' d' tail wing S X ∧
      Slope M F (row w) B J e' d' tail wing s ∧ i w ≠ e' := by
  have wx := present _ u _ p.here n
  have wy := present _ u _ h.here v
  obtain ⟨a,_,_⟩ := p.both h q m sz u xy n v r
    (fun _ t => z _ t _ wx) (fun _ t => z _ t _ wy) f g
  have eq := p.joint_face h q m sz u xy n v r
    (fun _ t => z _ t _ wx) (fun _ t => z _ t _ wy) f g
  subst S
  obtain ⟨J,c,d',tail,wing,res,sl⟩ := r.origin (p.lateral_away q m sz a u) (q.spine u)
  refine ⟨_,_,_,_,_,res,sl,?_⟩
  intro o
  obtain ⟨b,t⟩ := card_pos.mp (show 0 < J.card by rw [res.three];decide)
  apply z _ (res.fromRoot _ t) _ wx
  exact touching_face (by rw [sz _ (res.offer _ t).bridge.member,
    sz _ (q.link _ u _ p.here n).member]) (C := face w)
    (by rw [q.toPositions.face_size m sz u,sz _ (res.offer _ t).bridge.member])
    (by rw [q.named _ u,o];exact subset_insert _ _) subset_union_left

end Sauer.Anchors
