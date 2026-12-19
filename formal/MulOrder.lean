import MulWeave

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {ι β : Type*} [DecidableEq ι] {R : Finset ι}
variable {g : ι → β} {a b c d i j l : ι} {ρ : ι → ι → Prop}

omit [DecidableEq ι] in
theorem duo_eq (a b : ι) : duo a b = duo b a := by
  funext i j
  exact propext or_comm

omit [DecidableEq ι] in
theorem cross_rev (a b c d : ι) : cross a b c d = cross b a c d := by
  funext i j
  unfold cross
  rw [duo_eq a b]

omit [DecidableEq ι] in
theorem cross_swap (a b c d : ι) : cross a b c d = cross c d a b := by
  funext i j
  exact propext or_comm

def TriplePlan (R : Finset ι) (ρ : ι → ι → Prop) (a b c : ι) :=
  R = {a,b,c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ρ = duo a b

def QuadPlan (R : Finset ι) (ρ : ι → ι → Prop) (a b c d : ι) :=
  R = {a,b,c,d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ρ = cross a b c d

theorem TriplePlan.rev (e : TriplePlan R ρ a b c) : TriplePlan R ρ b a c := by
  obtain ⟨eq,ab,ac,bc,h⟩ := e
  exact ⟨by rw [eq];ext;simp [or_left_comm],ab.symm,bc,ac,h.trans (duo_eq _ _)⟩

theorem QuadPlan.rev (e : QuadPlan R ρ a b c d) : QuadPlan R ρ b a c d := by
  obtain ⟨eq,ab,ac,ad,bc,bd,cd,h⟩ := e
  exact ⟨by rw [eq];ext;simp [or_left_comm],ab.symm,bc,bd,ac,ad,cd,
    h.trans (cross_rev _ _ _ _)⟩

theorem QuadPlan.exchange (e : QuadPlan R ρ a b c d) : QuadPlan R ρ c d a b := by
  obtain ⟨eq,ab,ac,ad,bc,bd,cd,h⟩ := e
  exact ⟨by rw [eq];ext;simp [or_left_comm,or_comm],cd,ac.symm,bc.symm,
    ad.symm,bd.symm,ab,h.trans (cross_swap _ _ _ _)⟩

theorem Weave.order (z : Weave R g ρ) (r : ρ i j) :
    (∃ l, TriplePlan R ρ i j l) ∨ ∃ l k, QuadPlan R ρ i j l k := by
  cases z with
  | small => exact r.elim
  | three a b c eq ab ac bc =>
    have t : TriplePlan R (duo a b) a b c := ⟨eq,ab,ac,bc,rfl⟩
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨c,t⟩
    exact .inl ⟨c,t.rev⟩
  | four a b c d eq ab ac ad bc bd cd =>
    have t : QuadPlan R (cross a b c d) a b c d := ⟨eq,ab,ac,ad,bc,bd,cd,rfl⟩
    rcases r with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inr ⟨c,d,t⟩
    · exact .inr ⟨c,d,t.rev⟩
    · exact .inr ⟨a,b,t.exchange⟩
    exact .inr ⟨a,b,t.exchange.rev⟩

end Sauer.FourUse
