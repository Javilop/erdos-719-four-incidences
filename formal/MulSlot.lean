import MulFibre

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


abbrev Slot (α : Type*) := Finset α × Finset α

def tag (M F : Family α) (U : Finset α) (d : α) : Slot α :=
  (U, if d ∈ marks M F U then marks M F U else {d})

def localVars (M F : Family α) (U : Finset α) : Finset (Slot α) := by
  classical
  exact (U.filter (Flexible F M U)).image (tag M F U)

def slots (M F : Family α) : Finset (Slot α) := M.biUnion (localVars M F)

def budget (M F : Family α) (p : Slot α) : Family α :=
  p.2.biUnion (entries F M p.1)

def atRow (p : Slot α) : Finset α := p.1
def faceOf (p : Slot α) : Finset α := p.1 \ p.2

variable {p q : Slot α}

theorem mem_localVars : p ∈ localVars M F U ↔
    ∃ d ∈ U, Flexible F M U d ∧ tag M F U d = p := by
  classical
  simp [localVars, and_assoc]

theorem live : p ∈ slots M F ↔
    ∃ U ∈ M, ∃ d ∈ U, Flexible F M U d ∧ tag M F U d = p := by
  simp only [slots, mem_biUnion, mem_localVars]

theorem tag_live (hu : U ∈ M) (du : d ∈ U) (fr : Flexible F M U d) :
    tag M F U d ∈ slots M F := live.mpr ⟨U,hu,d,du,fr,rfl⟩

theorem row_live (h : p ∈ slots M F) : p.1 ∈ M := by
  rcases live.mp h with ⟨U,u,d,_,_,rfl⟩
  exact u

theorem tag_marked (hd : d ∈ marks M F U) :
    tag M F U d = (U, marks M F U) := by simp [tag, hd]

theorem tag_free (hd : d ∉ marks M F U) :
    tag M F U d = (U, ({d} : Finset α)) := by simp [tag, hd]

theorem tag_here (M F : Family α) (U : Finset α) (d : α) :
    d ∈ (tag M F U d).2 := by
  by_cases h : d ∈ marks M F U
  · rw [tag_marked h];exact h
  · rw [tag_free h];exact mem_singleton_self _

theorem shape (h : p ∈ slots M F) :
    (∃ d ∈ p.1, d ∉ marks M F p.1 ∧ p.2 = {d}) ∨
    (p.2 = marks M F p.1 ∧ p.2.Nonempty ∧ p.2.card ≤ 2) := by
  rcases live.mp h with ⟨U,u,d,hd,fr,rfl⟩
  by_cases e : d ∈ marks M F U
  · rw [tag_marked e]
    exact .inr ⟨rfl,⟨d,e⟩,fr.resolve_left (not_not.mpr e)⟩
  · rw [tag_free e]
    exact .inl ⟨d,hd,e,rfl⟩

theorem tag_recovers (h : p ∈ slots M F) (e : d ∈ p.2) :
    d ∈ p.1 ∧ Flexible F M p.1 d ∧ tag M F p.1 d = p := by
  rcases shape h with ⟨y,hy,n,eq⟩|⟨eq,_,n⟩
  · rw [eq,mem_singleton] at e
    subst y
    exact ⟨hy,.inl n,by rw [tag_free n,← eq]⟩
  · rw [eq] at e n
    exact ⟨mark_sub e,.inr n,by rw [tag_marked e,← eq]⟩

theorem debit : T ∈ budget M F p ↔ ∃ d ∈ p.2, T ∈ entries F M p.1 d := mem_biUnion

theorem charge_tag (t : T ∈ entries F M U d) : T ∈ budget M F (tag M F U d) :=
  debit.mpr ⟨d,tag_here _ _ _ _,t⟩

theorem pay_free (hd : d ∉ marks M F U) :
    budget M F (tag M F U d) = entries F M U d := by
  simp [budget, tag_free hd]

theorem face_free (hd : d ∉ marks M F U) :
    faceOf (tag M F U d) = U.erase d := by
  ext x
  simp [faceOf, tag_free hd, and_comm]

end Sauer.FourUse
