import AnclWheelTail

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

/-- If the two points prescribed by a cyclic hit are both absent
from H, the other two points of Y lie in H. -/
theorem overlap_rest (y4 : Y.card = 4) (m : (Y ∩ H).card = 2)
    (a₀ : a ∈ Y) (b₀ : b ∈ Y) (a₁ : a ∉ H) (b₁ : b ∉ H) (d : a ≠ b)
    (z : c ∈ Y) (r : c ≠ a) (s : c ≠ b) : c ∈ H :=
  ((overlap_three y4 m a₀ b₀ z d r.symm s.symm).resolve_left a₁).resolve_left b₁

/-- The two remaining cyclic configurations have one obstruction.
Once the exterior pair is known, Y is forced to use a base point
but none of the other points of H. -/
theorem Duel.deny (p : Duel M F U B I e d tail wing W R Y H)
    (q : Wheel M F U B I e d tail wing step pigment) (m : MaximalSize F M)
    (sz : Uniform 4 F) (a : k ∈ I) (h : Touch Y (wing k))
    (ix : step k ∉ H) (jx : tail k ∉ H) (r : b ∈ B)
    (sub : H ⊆ insert b (insert e (insert (tail (step k)) I)))
    (f : k ∉ H ∨ e ∉ H) : False := by
  obtain ⟨i,j⟩ := p.wheel_tail q m sz a h
  have y4 := sz _ p.right.bridge.member
  have eq := p.right.overlap m sz
  have z := q.next _ a
  have dif : step k ≠ tail k := fun l => p.side _ a (l ▸ z)
  have rest {c} : c ∈ Y → c ≠ step k → c ≠ tail k → c ∈ H :=
    overlap_rest y4 eq i j ix jx dif
  have shared : ∃ c ∈ B, c ∈ Y := by
    rcases f with w|w
    · have kk : k ∉ Y := fun g => w (rest g (q.change _ a).symm (p.foreign a).2.2.symm)
      have c : pigment k ∈ Y := h.symm.keep
        (by rw [q.form _ a];simp) kk (by rw [q.form _ a];simp)
        (fun l => (p.foreign a).1 (l ▸ q.colour _ a))
      exact ⟨_,q.colour _ a,c⟩
    obtain ⟨c,l,c₀⟩ := p.on_root
    have cu := (mem_inter.mp l).2
    have ch := rest c₀ (fun g => p.index _ z (g ▸ cu)) (fun g => p.outer _ a (g ▸ cu))
    have v := sub ch
    simp only [mem_insert] at v
    rcases v with v|v|v|v
    · exact ⟨_,v.symm ▸ r,c₀⟩
    · exact (w (v ▸ ch)).elim
    · exact (p.outer _ z (v ▸ cu)).elim
    exact (p.index _ v cu).elim
  obtain ⟨c,r₀,t⟩ := shared
  obtain ⟨d₀,d₁,g⟩ := p.wheel_forbid sz z r₀ t i
  have le : Y ∩ H ⊆ {b} := by
    intro x l
    obtain ⟨w,v⟩ := mem_inter.mp l
    have s := sub v
    simp only [mem_insert] at s
    rcases s with s|s|s|s
    · exact mem_singleton.mpr s
    · exact (d₀ (s ▸ w)).elim
    · exact (d₁ (s ▸ w)).elim
    exact (ix ((g x s w).symm ▸ v)).elim
  have := card_le_card le
  rw [eq,card_singleton] at this
  omega

end Sauer.Anchors
