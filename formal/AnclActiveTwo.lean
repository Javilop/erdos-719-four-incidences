import AnclActive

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
/-- The pair law then precludes every interior choice. -/
theorem Wing.both (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (xy : x ≠ y)
    (n : w ≠ x) (v : w ≠ y) (r : Held M F (row w) S N X)
    (l : ∀ A ∈ X, ¬Touch A (face w ∪ face x))
    (k : ∀ A ∈ X, ¬Touch A (face w ∪ face y))
    (f : ¬exposes S (face w ∪ face x)) (g : ¬exposes S (face w ∪ face y)) :
    d = i x ∧ e = i y ∧ s = t := by
  have a := p.turns q m sz u n r l f
  have b := h.turns q m sz u v r k g
  have away := q.away m sz h.here u v.symm (q.outer h.here).1 (q.tip _ h.here)
  have out := q.away m sz p.here u n.symm (q.outer p.here).1 (q.tip _ p.here)
  have side := q.away m sz h.here u v.symm (q.outer h.here).2.1 (q.outer h.here).2.2.2.2
  rcases p.law h q m sz xy with z|⟨j₀,o⟩|⟨j₀,o⟩|⟨j₀,_,_,o⟩
  · exact z
  · exact (away (o ▸ a j₀)).elim
  · exact (out (o ▸ b j₀)).elim
  exact (side (o ▸ a j₀)).elim

theorem Wing.unique_pair (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (xy : x ≠ y)
    (n : w ≠ x) (v : w ≠ y) (r : Held M F (row w) S N X)
    (l : ∀ A ∈ X, ¬Touch A (face w ∪ face x))
    (k : ∀ A ∈ X, ¬Touch A (face w ∪ face y))
    (f : ¬exposes S (face w ∪ face x)) (g : ¬exposes S (face w ∪ face y))
    (t' : Private M F (row x) T) : T = P := by
  obtain ⟨c,z,a⟩ := Sauer.Exchanges.Triples.outside m sz
    (q.member _ p.here) t'.mem t'.out t'.hit
  let o : Wing M F row Q x T c z := ⟨p.here,t',a⟩
  have b := p.both h q m sz u xy n v r l k f g
  have d₀ := o.both h q m sz u xy n v r l k f g
  rw [a.eq,p.owner.eq,b.1,d₀.1,b.2.2,d₀.2.2]

theorem Wing.joint_face (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : w ∈ Q) (xy : x ≠ y)
    (n : w ≠ x) (v : w ≠ y) (r : Held M F (row w) S N X)
    (l : ∀ A ∈ X, ¬Touch A (face w ∪ face x))
    (k : ∀ A ∈ X, ¬Touch A (face w ∪ face y))
    (f : ¬exposes S (face w ∪ face x)) (g : ¬exposes S (face w ∪ face y)) : S = insert s B := by
  obtain ⟨a,b,c⟩ := p.both h q m sz u xy n v r l k f g
  have r₀ := p.lateral_away q m sz a u
  have v₀ := h.lateral_away q m sz b u
  have y := p.expose q m sz u n r l f (fun z => r₀ (z.symm ▸ (q.outer u).1))
  have z := h.expose q m sz u v r k g (fun z => v₀ (z.symm ▸ (q.outer u).1))
  have off : s ∉ B := fun a => r₀ (q.spine u a)
  have distinct := (q.disjoint m sz p.here h.here xy).2.2.2
  apply eq_of_subset_of_card_le _ (by rw [r.triple y.1,card_insert_of_notMem off,q.two])
  intro x₀ t₀
  have b₀ := y.2 t₀
  have c₀ := z.2 t₀
  rw [p.flat_form q m sz a,mem_bar] at b₀
  rw [h.flat_form q m sz b,mem_bar] at c₀
  rw [mem_insert]
  grind

end Sauer.Anchors
