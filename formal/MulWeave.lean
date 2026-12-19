import MulLists

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {ι β : Type*} [DecidableEq ι] {R : Finset ι}
variable {g : ι → β} {a b c d i j l : ι} {ρ : ι → ι → Prop}

def duo (a b i j : ι) : Prop := i = a ∧ j = b ∨ i = b ∧ j = a

def cross (a b c d i j : ι) : Prop := duo a b i j ∨ duo c d i j

def Few (R : Finset ι) (g : ι → β) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c → b ≠ c →
    g a = g b → g a ≠ g c

inductive Weave (R : Finset ι) (g : ι → β) : (ι → ι → Prop) → Prop
| small (le : R.card ≤ 2) : Weave R g (fun _ _ => False)
| three (a b c : ι) (el : R = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (diff : g a ≠ g b) : Weave R g (duo a b)
| four (a b c d : ι) (el : R = {a,b,c,d}) (ab : a ≠ b) (ac : a ≠ c)
    (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (diff : g a ≠ g b) (other : g c ≠ g d) : Weave R g (cross a b c d)

omit [DecidableEq ι] in
theorem duo_swap (h : duo a b i j) : duo a b j i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

theorem Weave.flip (r : Weave R g ρ) (h : ρ i j) : ρ j i := by
  cases r with
  | small => exact h.elim
  | three => exact duo_swap h
  | four => exact Or.imp duo_swap duo_swap h

theorem Weave.left (r : Weave R g ρ) (h : ρ i j) : i ∈ R := by
  cases r with
  | small => exact h.elim
  | three a b c el =>
    rw [el]
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  | four a b c d el =>
    rw [el]
    rcases h with (⟨rfl,_⟩|⟨rfl,_⟩)|(⟨rfl,_⟩|⟨rfl,_⟩) <;> simp

theorem Weave.different (r : Weave R g ρ) (h : ρ i j) : g i ≠ g j := by
  cases r with
  | small => exact h.elim
  | three a b c _ _ _ _ e =>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  | four a b c d _ _ _ _ _ _ _ e f =>
    rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact e
    · exact e.symm
    · exact f
    exact f.symm

theorem Weave.only (r : Weave R g ρ) (e : ρ i j) (f : ρ i l) : j = l := by
  cases r with
  | small => exact e.elim
  | three a b c _ ab =>
    unfold duo at e f
    grind
  | four a b c d _ ab ac ad bc bd cd =>
    unfold cross duo at e f
    grind

end Sauer.FourUse
