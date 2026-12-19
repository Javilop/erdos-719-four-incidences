import AnclOneCompanion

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
/-- If neither of the two relevant connectors can be paid by
the reserved face, the component is a companion. -/
theorem Wing.companion (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (xy : x ≠ y)
    (n : w ≠ x) (v : w ≠ y) (r : Held M F (row w) S N X)
    (z : Apart X X') (present : Present Q face X')
    (f : ¬exposes S (face w ∪ face x)) (g : ¬exposes S (face w ∪ face y)) :
    S = insert s B ∧ Companion M F (row x) (row w) B d s (i y) (j y) (i w) X X' := by
  have wx := present _ u _ p.here n
  have wy := present _ u _ h.here v
  have l (A) (t : A ∈ X) := z _ t _ wx
  have k (A) (t : A ∈ X) := z _ t _ wy
  obtain ⟨a,b,c⟩ := p.both h q m sz u xy n v r l k f g
  obtain ⟨J,c',d',tail,wing,res,sl,_⟩ := p.origin h q m sz u xy n v r z present f g
  have eq := q.join_bar u p.here
  rw [← a,bar_symm] at eq
  have cr := q.link _ u _ p.here n
  rw [eq] at cr
  have ir := present _ p.here _ h.here xy
  rw [q.join_bar p.here h.here,← a] at ir
  have inX : bar B d (i w) ∈ X' := eq ▸ wx
  refine ⟨p.joint_face h q m sz u xy n v r l k f g,p.arm h q m sz xy a b c,
    ⟨P,p.privateAt,p.owner,fun _ j => p.unique_pair h q m sz u xy n v r l k f g j⟩,
    ir,inX,J,c',d',tail,wing,?_,res.fromRoot⟩
  exact ⟨sl,q.spine p.here,p.owner.hole,a.symm ▸ q.tip _ p.here,p.owner.new,
    (q.outer u).1,fun j => n (q.distinct u p.here j),cr,
    fun _ i y => z _ (res.fromRoot _ i) _ inX y.symm⟩

/-- A companion may release exactly one of its two marks as a
choice of payment. Keep that position, and omit the other one
in each of the three colors. -/
def MayRelease (M F : Family α) (W U S : Finset α) (X Y : Family α) : Prop :=
  ∃ B a s h u w, S = insert s B ∧ Companion M F W U B a s h u w X Y

theorem Wing.releases (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (xy : x ≠ y)
    (n : w ≠ x) (v : w ≠ y) (r : Held M F (row w) S N X)
    (z : Apart X X') (present : Present Q face X')
    (f : ¬exposes S (face w ∪ face x)) (g : ¬exposes S (face w ∪ face y)) :
    MayRelease M F (row x) (row w) S X X' :=
  ⟨B,d,s,i y,j y,i w,p.companion h q m sz u xy n v r z present f g⟩

theorem Direct.one_reservation (q : Direct M F row face Q)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (xy : x ≠ y)
    (n : w ≠ x) (v : w ≠ y) (r : Held M F (row w) S N X)
    (z : Apart X X') (present : Present Q face X')
    (a : x ∈ spotted M F row Q) (b : y ∈ spotted M F row Q) :
    exposes S (face w ∪ face x) ∨ exposes S (face w ∪ face y) ∨
      (MayRelease M F (row x) (row w) S X X' ∧ MayRelease M F (row y) (row w) S X X') := by
  by_cases f : exposes S (face w ∪ face x)
  · exact .inl f
  by_cases g : exposes S (face w ∪ face y)
  · exact .inr (.inl g)
  obtain ⟨B,i,j,o⟩ := q.spokes m sz
  obtain ⟨P,d,s,p⟩ := q.with_wing m sz a
  obtain ⟨H,e,t,h⟩ := q.with_wing m sz b
  exact .inr (.inr ⟨p.releases h o m sz u xy n v r z present f g,
    h.releases p o m sz u xy.symm v n r z present g f⟩)

end Sauer.Anchors
