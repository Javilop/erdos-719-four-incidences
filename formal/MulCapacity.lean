import MulSlot

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q : Slot α}

def Light (M F : Family α) (p : Slot α) : Prop :=
  (marks M F p.1).card ≤ 1 ∧ ∃ d ∈ p.1, d ∉ marks M F p.1 ∧ p.2 = {d}

theorem exactly_free (h : Light M F p) :
    ∃ d ∈ p.1, d ∉ marks M F p.1 ∧ faceOf p = p.1.erase d ∧
      budget M F p = entries F M p.1 d := by
  obtain ⟨d,u,n,e⟩ := h.2
  have eq : tag M F p.1 d = p := by rw [tag_free n,← e]
  exact ⟨d,u,n,by simpa only [eq] using face_free n,by simpa only [eq] using pay_free n⟩

theorem bound_mark (m : MaximalSize F M) (sz : Uniform k F) (bound : Bounded F M)
    (hu : U ∈ M) (n : (marks M F U).card ≤ 2) :
    ((marks M F U).biUnion (entries F M U)).card ≤ 2 := by
  refine card_biUnion_le.trans ?_
  by_cases h : (marks M F U).card ≤ 1
  · have le : ∀ d ∈ marks M F U, (entries F M U d).card ≤ 2 := by
      intro d hd
      have t := marked_charge m sz bound hu hd
      rw [quota,if_pos h] at t
      omega
    exact (sum_le_sum le).trans (by simp; omega)
  · have le : ∀ d ∈ marks M F U, (entries F M U d).card ≤ 1 := by
      intro d hd
      have t := marked_charge m sz bound hu hd
      rw [quota,if_neg h] at t
      omega
    exact (sum_le_sum le).trans (by simpa using n)

theorem capacity (m : MaximalSize F M) (sz : Uniform k F) (bound : Bounded F M)
    (h : p ∈ slots M F) :
    (budget M F p).card ≤ 2 ∨ (Light M F p ∧ (budget M F p).card = 3) := by
  have hu := row_live h
  rcases shape h with ⟨d,hd,z,e⟩|⟨e,_,n⟩
  · have eq : tag M F p.1 d = p := by rw [tag_free z,← e]
    have w := pay_free z
    rw [eq] at w
    have le := charged m bound hu hd
    rw [w]
    by_cases c : (marks M F p.1).card ≤ 1
    · rw [quota,if_pos c] at le
      by_cases sm : (entries F M p.1 d).card ≤ 2
      · exact .inl sm
      exact .inr ⟨⟨c,d,hd,z,e⟩,by omega⟩
    · rw [quota,if_neg c] at le
      exact .inl (by omega)
  · rw [e] at n
    left
    rw [budget,e]
    exact bound_mark m sz bound hu n

theorem card_cap (m : MaximalSize F M) (sz : Uniform k F) (bound : Bounded F M)
    (h : p ∈ slots M F) : (budget M F p).card ≤ 3 := by
  rcases capacity m sz bound h with a|⟨_,a⟩ <;> omega

theorem two_only (m : MaximalSize F M) (sz : Uniform k F) (bound : Bounded F M)
    (h : p ∈ slots M F) (high : 2 ≤ (marks M F p.1).card) :
    (budget M F p).card ≤ 2 := by
  rcases capacity m sz bound h with a|⟨⟨b,_⟩,_⟩
  · exact a
  omega

end Sauer.FourUse
