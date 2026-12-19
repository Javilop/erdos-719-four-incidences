import AnclBasis
import AnclWheelCases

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
/-- A fixed triple in two lateral replacements must be the common
face of that lateral source. -/
theorem Slope.single_face (q : Slope M F U B I e d tail wing x) (t : A.card = 3)
    (n : insert x B ≠ A) (u : i ∈ I) (v : j ∈ I) (a : A ⊆ wing i) (b : A ⊆ wing j) :
    i = j := by
  by_contra f
  apply n
  symm
  apply eq_of_subset_of_card_le _ (by rw [q.triple,t])
  intro y h
  rw [q.formula _ u] at a
  rw [q.formula _ v] at b
  have z := (q.cross u v f).2.2
  have l := mem_bar.mp (a h)
  have k := mem_bar.mp (b h)
  rw [mem_insert]
  grind

theorem Wheel.missing_tail (q : Wheel M F U B I e d tail wing step pigment)
    (u : i ∈ I) (v : j ∈ I) (n : i ≠ j) : tail i ∉ wing j := by
  have a := (q.foreign u).2.1
  have b := q.side _ u
  have c := q.next _ v
  have g := q.colour _ v
  have h := (q.cross u v n).2.2
  rw [q.form _ v]
  simp only [mem_insert,mem_singleton]
  grind

theorem Wheel.other_tip (q : Wheel M F U B I e d tail wing step pigment)
    (u : i ∈ I) (v : j ∈ I) (n : i ≠ j)
    (a : Touch (wing i) (wing j)) : step j = i := by
  have y : i ∈ wing j := a.keep (by rw [q.form _ u]; simp) (q.missing_tail u v n)
    (by rw [q.form _ u];simp) (q.foreign u).2.2.symm
  rw [q.form _ v] at y
  have g := q.colour _ v
  have k := (q.foreign u).1
  have m := (q.cross u v n).1
  simp only [mem_insert,mem_singleton] at y
  grind

theorem third_index (t : I.card = 3) (u : i ∈ I) (v : j ∈ I) (n : i ≠ j) :
    ∃ k ∈ I, i ≠ k ∧ j ≠ k := by
  obtain ⟨k,w⟩ := card_pos.mp (show 0 < ((I.erase i).erase j).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,v⟩),card_erase_of_mem u,t];decide)
  obtain ⟨l,r⟩ := mem_erase.mp w
  obtain ⟨f,g⟩ := mem_erase.mp r
  exact ⟨k,g,f.symm,l.symm⟩

theorem Wheel.single_face (q : Wheel M F U B I e d tail wing step pigment)
    (sz : Uniform 4 F) (t : A.card = 3) (u : i ∈ I) (v : j ∈ I)
    (a : A ⊆ wing i) (b : A ⊆ wing j) : i = j := by
  by_contra n
  have r := sz _ (q.offer _ u).privateAt.mem
  have y : Touch (wing i) (wing j) :=
    touching_face (by rw [r,sz _ (q.offer _ v).privateAt.mem]) (by rw [r,t]) a b
  have s := q.other_tip u v n y
  have g := q.other_tip v u (Ne.symm n) y.symm
  obtain ⟨k,w,h,l⟩ := third_index q.three u v n
  rcases q.turn u v w n h l with p|p
  · exact h (s.symm.trans p.2.1)
  exact l (g.symm.trans p.1)

end Sauer.Anchors
