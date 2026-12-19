import MulMatch

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q r t l : Slot α}

def Clan (M F : Family α) (U : Finset α) : Prop :=
  U ∈ M ∧ (marks M F U).card = 2

def InClan (M F : Family α) (U : Finset α) (p : Slot α) : Prop :=
  p ∈ slots M F ∧ p.1 = U

theorem Clan.members (h : Clan M F U) (m : MaximalSize F M) (sz : Uniform 4 F) :
    ∃ a b c, InClan M F U a ∧ InClan M F U b ∧ InClan M F U c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have n : (U \ marks M F U).card = 2 := by
    rw [card_sdiff_of_subset mark_sub,sz U (m.1 h.1), h.2]
  obtain ⟨x,y,xn,eq⟩ := card_eq_two.mp n
  obtain ⟨xd,xo⟩ := mem_sdiff.mp (show x ∈ U \ marks M F U by simp [eq])
  obtain ⟨yd,yo⟩ := mem_sdiff.mp (show y ∈ U \ marks M F U by simp [eq])
  obtain ⟨z,zm⟩ := card_pos.mp (h.2.symm ▸ (show 0 < 2 by decide))
  refine ⟨tag M F U x, tag M F U y, tag M F U z,
    ⟨tag_live h.1 xd (.inl xo),rfl⟩,⟨tag_live h.1 yd (.inl yo),rfl⟩,
    ⟨tag_live h.1 (mark_sub zm) (.inr h.2.le),rfl⟩,?_,?_,?_⟩
  · simp [tag_free xo, tag_free yo, xn]
  · intro j
    rw [tag_free xo,tag_marked zm] at j
    exact xo (show x ∈ marks M F U by
      have l : ({x} : Finset α) = marks M F U := congrArg Prod.snd j
      rw [← l];simp)
  · intro j
    rw [tag_free yo,tag_marked zm] at j
    exact yo (show y ∈ marks M F U by
      have l : ({y} : Finset α) = marks M F U := congrArg Prod.snd j
      rw [← l];simp)

theorem Clan.third (h : Clan M F U) (m : MaximalSize F M)
    (sz : Uniform 4 F) (p q : Slot α) :
    ∃ c, InClan M F U c ∧ c ≠ p ∧ c ≠ q := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := h.members m sz
  by_contra! deny
  have i := deny a ha
  have j := deny b hb
  have k := deny c hc
  by_cases u : a = p
  · subst p
    exact bc ((j ab.symm).trans (k ac.symm).symm)
  by_cases v : b = p
  · subst p
    exact ac ((i u).trans (k bc.symm).symm)
  exact ab ((i u).trans (j v).symm)

abbrev Heads (α : Type*) := Finset α → Slot α × Slot α

def Picks (M F : Family α) (h : Heads α) : Prop :=
  ∀ U, Clan M F U → InClan M F U (h U).1 ∧ InClan M F U (h U).2 ∧ (h U).1 ≠ (h U).2

theorem picks_exist (m : MaximalSize F M) (sz : Uniform 4 F) :
    ∃ h, Picks M F h := by
  classical
  have g : ∀ U : Finset α, ∃ t : Slot α × Slot α, Clan M F U →
      InClan M F U t.1 ∧ InClan M F U t.2 ∧ t.1 ≠ t.2 := by
    intro U
    by_cases v : Clan M F U
    · obtain ⟨a,b,_,ha,hb,_,ab,_⟩ := v.members m sz
      exact ⟨(a,b),fun _ => ⟨ha,hb,ab⟩⟩
    exact ⟨((∅,∅),(∅,∅)),fun t => (v t).elim⟩
  choose h a using g
  exact ⟨h,a⟩

end Sauer.FourUse
