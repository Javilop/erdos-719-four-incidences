import MulWeave

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.FourUse
variable {ι β : Type*} [DecidableEq ι]
variable {R : Finset ι} {Q : Finset β} {p q : β}
variable {g f : ι → β} {a b c d i j l : ι}
variable {ρ : ι → ι → Prop}
omit [DecidableEq ι] in
theorem duo_image (f : ι → β) (h : duo a b i j) :
    duo (f a) (f b) (f i) (f j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem weave_change (h : Weave R g ρ) (u : ∀ i ∈ R, f i = g i) :
    Weave R f ρ := by
  cases h with
  | small l => exact .small l
  | three a b c e ab ac bc d =>
    rw [e] at u
    exact .three a b c e ab ac bc (by rw [u a (by simp),u b (by simp)];exact d)
  | four a b c d e ab ac ad bc bd cd l s =>
    rw [e] at u
    exact .four a b c d e ab ac ad bc bd cd
      (by rw [u a (by simp),u b (by simp)];exact l)
      (by rw [u c (by simp),u d (by simp)];exact s)

def Extendable (R : Finset ι) (g : ι → β) (ρ : ι → ι → Prop)
    (Q : Finset β) (i : ι) : Prop :=
  ∃ q ∉ Q, ∃ σ, Weave (insert i R) g σ ∧
    ∀ x y, σ x y → ρ x y ∨ duo (g i) q (g x) (g y)

def SaturatedAt (R : Finset ι) (g : ι → β) (ρ : ι → ι → Prop) (Q : Finset β) : Prop :=
  ∀ x ∈ R, g x ∈ Q → ∃ y, ρ x y

theorem weave_add_two (i0 : i ∉ R) (u : g i ∈ Q)
    (d : R.card ≤ 2) (t : SaturatedAt R g (fun _ _ => False) Q) (o : q ∉ Q) :
    Extendable R g (fun _ _ => False) Q i := by
  by_cases e : R.card = 2
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
    have d : g a ∉ Q := fun x => (t a (by simp) x).elim fun _ v => v
    simp only [mem_insert,mem_singleton,not_or] at i0
    refine ⟨_,d,duo i a,.three i a b rfl i0.1 i0.2 ab (fun x => d (x ▸ u)),?_⟩
    exact fun _ _ h => .inr (duo_image g h)
  refine ⟨_,o,fun _ _ => False,.small ?_,fun _ _ h => h.elim⟩
  rw [card_insert_of_notMem i0]
  omega

end Sauer.Anchors
