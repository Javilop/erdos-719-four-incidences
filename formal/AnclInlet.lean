import AnclOnPage

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {ι β : Type*} [DecidableEq ι]
variable {R : Finset ι} {Q : Finset β} {p q : β}
variable {g f : ι → β} {a b c d i j l : ι}
variable {ρ : ι → ι → Prop}
theorem weave_add_three (i0 : i ∉ R) (u : g i ∈ Q)
    (e : R = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (d : g a ≠ g b) (t : SaturatedAt R g (duo a b) Q) :
    Extendable R g (duo a b) Q i := by
  subst R
  have n : g c ∉ Q := by
    intro x
    obtain ⟨y,h⟩ := t c (by simp) x
    rcases h with ⟨r,_⟩|⟨r,_⟩
    · exact ac r.symm
    exact bc r.symm
  simp only [mem_insert,mem_singleton,not_or] at i0
  refine ⟨_,n,cross i c a b,.four i c a b ?_ i0.2.2 i0.1 i0.2.1 ac.symm bc.symm ab
    (fun x => n (x ▸ u)) d,?_⟩
  · ext x
    simp only [mem_insert,mem_singleton]
    tauto
  intro x y h
  exact Or.symm (Or.imp (duo_image g) id h)

theorem weave_grow (h : Weave R g ρ) (o : q ∉ Q) (i0 : i ∉ R) (u : g i ∈ Q)
    (l : (insert i R).card ≤ 4) (t : SaturatedAt R g ρ Q) :
    Extendable R g ρ Q i := by
  cases h with
  | small d => exact weave_add_two i0 u d t o
  | three a b c e ab ac bc d => exact weave_add_three i0 u e ab ac bc d t
  | four a b c d e ab ac ad bc bd cd _ _ =>
    rw [card_insert_of_notMem i0,e] at l
    simp [ab,ac,ad,bc,bd,cd] at l

end Sauer.Anchors
