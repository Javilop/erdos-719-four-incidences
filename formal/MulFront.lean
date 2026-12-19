import OrTip
import Decomposition

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}

/-- A position may supply a variable, subject to the separate
    exception for a single mark with several private replacements. -/
def Flexible (F M : Family α) (U : Finset α) (d : α) : Prop :=
  d ∉ marks M F U ∨ (marks M F U).card ≤ 2

theorem front (m : MaximalSize F M) (sz : Uniform k F) (ov : T ∈ overlap F M) :
    ∃ U ∈ M, ∃ d y, Owner U T d y ∧ Flexible F M U d := by
  obtain ⟨ft,nt,npr⟩ := mem_overlap.mp ov
  by_contra! h
  apply exchange m sz ft nt
  intro U hu
  obtain ⟨hU,hit⟩ := in_contact.mp hu
  obtain ⟨d,y,o⟩ := outside m sz hU ft nt hit
  have nh := h U hU d y o
  have hd : d ∈ marks M F U := by
    by_contra hn
    exact nh (.inl hn)
  have hk : 3 ≤ (marks M F U).card := by
    by_contra! hn
    exact nh (.inr (by omega))
  obtain ⟨z,t⟩ := top_exists m sz hU (by omega)
  have ne : z ≠ y := by
    intro hy
    subst y
    apply npr U hU
    rw [o.eq]
    exact t.atMark d hd
  apply t.available o ne
  rw [card_erase_of_mem hd]
  omega

theorem two_contacts (m : MaximalSize F M) (sz : Uniform k F)
    (ov : T ∈ overlap F M) :
    ∃ U ∈ M, ∃ V ∈ M, U ≠ V ∧
      ∃ d y e z, Owner U T d y ∧ Flexible F M U d ∧ Owner V T e z := by
  obtain ⟨ft,nt,npr⟩ := mem_overlap.mp ov
  obtain ⟨U,hU,d,y,o,f⟩ := front m sz ov
  obtain ⟨A,hA,B,hB,ab⟩ := one_lt_card.mp (long_contact m ft nt npr)
  have : ∃ V ∈ contacts M T, U ≠ V := by
    by_cases h : U = A
    · exact ⟨B,hB,h.symm ▸ ab⟩
    exact ⟨A,hA,h⟩
  obtain ⟨V,hV,nv⟩ := this
  obtain ⟨hv,hit⟩ := in_contact.mp hV
  obtain ⟨e,z,p⟩ := outside m sz hv ft nt hit
  exact ⟨U,hU,V,hv,nv,d,y,e,z,o,f,p⟩

end Sauer.FourUse
