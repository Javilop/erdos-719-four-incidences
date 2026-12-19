import AnclCommon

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

/-- Two contacts at the root rule out a lateral hit by the other
member of the exchange. Its three prescribed points would miss H. -/
theorem Duel.slope_two (p : Duel M F U B I e d tail wing W R Y H)
    (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I) (w : k ∈ I) (n : i ≠ j)
    (a : Touch H (bar B e i)) (b : Touch H (bar B e j))
    (l : Touch Y (wing k)) (off : ¬insert x B ⊆ Y) : False := by
  obtain ⟨c,r,h,g,_⟩ := p.tip m sz u v n a b
  have y4 := sz _ p.right.bridge.member
  obtain ⟨z,t,_,f,f₀,f₁⟩ := q.parts m sz w y4 l off (p.external w).1
  have hit := overlap_three y4 (p.right.overlap m sz) z t f₁ (q.no_tail _ w)
    (fun e => q.off (e.symm ▸ f₀)) (fun e => (q.foreign w).2.1 (e.symm ▸ f₀))
  have g' : f ≠ c := fun z => g (z ▸ f₁)
  have ex := q.out
  have ix := q.missingIndex
  have e₀ := q.root_tip.1
  have ek := q.outer _ w
  have ik := q.side _ w
  have cu := q.core r
  have ib := (q.foreign u).1
  have jb := (q.foreign v).1
  have eb := q.first
  rw [h] at hit
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with h₀|h₀|h₀ <;> grind

/-- Two lateral hits by a connector Y force both contact faces.
The face in W contains the base point, and the face in R
contains x instead. -/
theorem Duel.slope_shape (p : Duel M F U B I e d tail wing W R Y H)
    (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I)
    (n : i ≠ j) (t : b ∈ B) (h : Y = {b,x,tail i,tail j}) :
    b ∈ W ∧ b ∉ R ∧ x ∉ W ∧ x ∈ R ∧ tail i ∈ R ∧ tail j ∈ R := by
  obtain ⟨a,g,l⟩ := p.on_root
  obtain ⟨aw,au⟩ := mem_inter.mp g
  have eq : a = b := by
    have := q.out
    have := q.outer _ u
    have := q.outer _ v
    rw [h] at l
    simp only [mem_insert,mem_singleton] at l
    grind
  have bw := eq ▸ aw
  have side (T : Finset α) (szT : T.card = 4) (hit : Touch T Y)
      (fi : ¬Touch T (wing i)) (fj : ¬Touch T (wing j)) :
      ¬(b ∈ T ∧ x ∈ T) := by
    rintro ⟨bt,xt⟩
    rw [q.formula _ u] at fi
    rw [q.formula _ v] at fj
    have ai : tail i ∉ T := fun k => fi (tri_bar q.two szT t bt xt k q.off
      (q.foreign u).2.1 (q.no_tail _ u))
    have aj : tail j ∉ T := fun k => fj (tri_bar q.two szT t bt xt k q.off
      (q.foreign v).2.1 (q.no_tail _ v))
    exact (q.cross u v n).2.2 (hit.symm.unique (by rw [h];simp) ai (by rw [h];simp) aj)
  have f := side W (sz _ (m.1 p.right.bridge.left.1)) p.right.bridge.left.2
    (p.external u).2.2.2.2 (p.external v).2.2.2.2
  have g := side R (sz _ (m.1 p.right.bridge.flip.left.1)) p.right.bridge.flip.left.2
    (p.external u).2.2.2.1 (p.external v).2.2.2.1
  have nw : x ∉ W := fun k => f ⟨bw,k⟩
  have xr : x ∈ R := by
    by_contra z
    have xy : x ∈ Y := by rw [h];simp
    have sub : Y.erase x ⊆ W ∩ R := subset_inter
      (p.right.bridge.left.2.symm.side xy nw) (p.right.bridge.flip.left.2.symm.side xy z)
    have := card_le_card sub
    rw [card_erase_of_mem xy,sz _ p.right.bridge.member,
      (common_two m sz p.right.bridge p.pair).1] at this
    omega
  have nr : b ∉ R := fun k => g ⟨k,xr⟩
  have r := p.right.bridge.flip.left.2.symm
  exact ⟨bw,nr,nw,xr,r.keep (by rw [h];simp) nr (by rw [h];simp)
    (fun k => (q.foreign u).2.1 (k.symm ▸ t)),
    r.keep (by rw [h];simp) nr (by rw [h];simp) (fun k => (q.foreign v).2.1 (k.symm ▸ t))⟩

end Sauer.Anchors
