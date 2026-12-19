import AnclSlopeTwo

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

/-- Both sides of an exchange with no common face must have at
least one contact of lateral type. -/
theorem Duel.slope_both (p : Duel M F U B I e d tail wing W R Y H)
    (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M) (sz : Uniform 4 F)
    (off : ¬insert x B ⊆ Y) (skip : ¬insert x B ⊆ H) :
    (∃ i ∈ I, Touch Y (wing i)) ∧ (∃ i ∈ I, Touch H (bar B e i) ∨ Touch H (wing i)) := by
  constructor
  · by_contra! no
    apply skip
    exact q.forced m sz (sz _ p.right.privateAt.mem) p.exterior.2
      (fun _ i => (p.external i).2.1) (fun _ i => (p.block _ i).resolve_left (no _ i))
  by_contra no
  apply off
  apply q.forced m sz (sz _ p.right.bridge.member) p.exterior.1 (fun _ i => (p.external i).1)
  intro j u
  exact .inr ((p.block _ u).resolve_right (fun k => no ⟨_,u,k⟩))

/-- If H contacts one root spoke, Y must contact the other two
replacements. The face of Y in R then avoids the only possible
point of contact with the three required points of H. -/
theorem Duel.slope_no_root (p : Duel M F U B I e d tail wing W R Y H)
    (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M) (sz : Uniform 4 F)
    (off : ¬insert x B ⊆ Y) (skip : ¬insert x B ⊆ H)
    (u : i ∈ I) : ¬Touch H (bar B e i) := by
  intro hi
  obtain ⟨k,w,hk⟩ := (p.slope_both q m sz off skip).1
  have another (j) (v : j ∈ I.erase i) : Touch Y (wing j) := by
    obtain ⟨n,v⟩ := mem_erase.mp v
    rcases p.block _ v with h|h|h
    · exact h
    · exact (p.slope_two q m sz u v w n.symm hi h hk off).elim
    exact (q.single m sz u v (sz _ p.right.privateAt.mem) hi h skip
      p.exterior.2 (fun _ t => (p.external t).2.1)).elim
  obtain ⟨j,v,l,r,n⟩ := one_lt_card.mp
    (show 1 < (I.erase i).card by rw [card_erase_of_mem u,p.three];decide)
  have j₀ := (mem_erase.mp v).2
  have l₀ := (mem_erase.mp r).2
  obtain ⟨b,t,eq⟩ := q.double m sz j₀ l₀ n (sz _ p.right.bridge.member)
    (another _ v) (another _ r) off (fun _ k => (p.external k).1)
  have br := (p.slope_shape q m sz j₀ l₀ n t eq).2.1
  obtain ⟨a,g,_,_,c,hc,ch⟩ := p.at_contact m sz u (sz _ p.right.privateAt.mem)
    hi p.exterior.2 (p.external u).2.1
  have ub := q.first
  have ei : e ≠ i := fun z => p.index _ u (z ▸ p.root_tip.1)
  have hit := overlap_three (sz _ p.right.privateAt.mem)
    ((congrArg card (inter_comm H Y)).trans (p.right.overlap m sz)) ch a g
    (fun z => q.first (z ▸ hc)) (fun z => (q.foreign u).1 (z ▸ hc)) ei
  have nh : b ∉ H := fun l => br (p.right.meet_row m sz
    (mem_inter.mpr ⟨by rw [eq];simp,l⟩))
  have g₁ := p.core hc
  have g₂ := p.root_tip.1
  have g₃ := p.outer _ j₀
  have g₄ := p.outer _ l₀
  have g₅ := p.side _ j₀
  have g₆ := p.side _ l₀
  have g₇ := q.out
  have g₈ := q.missingIndex
  have g₉ := (p.foreign u).1
  rw [eq] at hit
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with h₀|h₀|h₀ <;> grind

end Sauer.Anchors
