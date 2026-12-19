import AnclBorder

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
variable {J : Finset α} {v' s' : α}
variable {j' : α}
/-- The extra source at U rules out an arm of a different
companion at W. Of three source indices use one avoiding W
and the other companion's prescribed complementary point. -/
theorem Along.disjoint (p : Along M F U B I e d tail wing x W a w) (q : Arm M F W A a x h u)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (f : ¬Touch (bar B a w) (bar A a h))
    (g : ∀ i ∈ I, ¬Touch (bar B e i) (bar A a h)) : False := by
  obtain ⟨i,l,y,k⟩ := p.spare u
  have z := (p.no_core q sz f).2
  obtain ⟨r,s⟩ := p.sections m sz l y
  have miss : x ∉ bar B e i := by
    intro b
    exact (mem_bar.mp b).elim (fun a => p.missingIndex (a.symm ▸ l))
      (fun a => a.elim (fun t => p.out (t.symm ▸ p.root_tip.1)) p.off)
  have no : u ∉ bar B x (tail i) := by
    intro b
    exact (mem_bar.mp b).elim k.symm
      (fun a => a.elim q.not_tail.symm (fun t => q.tail (p.spine t)))
  apply (p.offer _ l).chain q.offer p.cross m (p.apart _ l)
    (fun t => p.bridge m sz p.cross l y (fun v => p.missing (v (mem_insert_self _ _))) t.symm)
    f (fun t => q.cross sz p.cross.member p.cross.flip.left.2
      (mem_bar.mpr (.inr (.inl rfl))) (fun b => f b.symm) t.symm)
  intro Y j H b
  simp only [mem_insert,mem_singleton] at j b
  rw [p.formula _ l] at j
  rcases j with rfl|rfl <;> rcases b with rfl|rfl
  · exact g _ l
  · exact q.avoid z r (.inl miss)
  · exact p.no_hit q sz f
  exact q.avoid z s (.inr no)

end Sauer.Anchors
