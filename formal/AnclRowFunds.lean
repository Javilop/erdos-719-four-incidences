import AnclDrop

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products Sauer.FourUse
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {M F X Y K L C : Family α} {U T N D P H A B W S : Finset α}
variable {d e a b y z : α} {p q : Slot α} {s : Panel α} {c c' : Fin 3}
variable {V Q J : Finset (Slot α)} {Adj : Slot α → Slot α → Prop}
variable {links : Finset (Slot α) → Family α}
variable {allowed : Finset (Slot α) → Finset α → Slot α → Slot α → Prop}
variable {O : Fin 3 → Finset (Slot α)} {guardRows : Family α} {buy : Fin 3 → Family α}
variable {f : Finset α → Fin 3 → Finset α} {u : Finset α → Fin 3 → Family α}
theorem row_funds (w : U ∈ M) (z : U.card = 4) :
    4 - (marks M F U).card +
      (if 1 ≤ (marks M F U).card ∧ (marks M F U).card ≤ 2 then 1 else 0) ≤
      (rowVars (slots M F) U).card := by
  let I := (U \ marks M F U).image (tag M F U)
  have size : I.card = 4 - (marks M F U).card := by
    have e : Set.InjOn (tag M F U) (↑(U \ marks M F U) : Set α) := by
      intro a i b k h
      rw [tag_free (mem_sdiff.mp i).2,tag_free (mem_sdiff.mp k).2] at h
      exact singleton_inj.mp (congrArg Prod.snd h)
    unfold I
    rw [card_image_of_injOn e,card_sdiff_of_subset mark_sub,z]
  have sub : I ⊆ localVars M F U := by
    intro p i
    obtain ⟨d,a,rfl⟩ := mem_image.mp i
    exact mem_localVars.mpr ⟨d,(mem_sdiff.mp a).1,.inl (mem_sdiff.mp a).2,rfl⟩
  rw [row_valid w,← size]
  split
  · rename_i h
    obtain ⟨d,i⟩ := card_pos.mp h.1
    have k : keySlot M F U ∈ localVars M F U :=
      mem_localVars.mpr ⟨d,mark_sub i,.inr h.2,tag_marked i⟩
    have v : keySlot M F U ∉ I := by
      intro o
      obtain ⟨e,a,b⟩ := mem_image.mp o
      rw [tag_free (mem_sdiff.mp a).2] at b
      have n : ({e} : Finset α) = marks M F U := congrArg Prod.snd b
      exact (mem_sdiff.mp a).2 (n ▸ mem_singleton_self e)
    rw [← card_insert_of_notMem v]
    exact card_le_card (insert_subset k sub)
  exact card_le_card sub

theorem Register.budget (r : Register M F s O buy) (g : Selects M F s)
    (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) (w : U ∈ M) :
    3 + (if U ∈ oneRows M F then 1 else 0 : ℕ) + (if marks M F U = ∅ then 1 else 0 : ℕ) ≤ (rowVars (slots M F) U).card + ∑ c, rebate M F s O buy U c := by
  have z := sz _ (m.1 w)
  have bound₀ := row_funds (F := F) w z
  have bound₁ : (marks M F U).card ≤ 4 := (card_le_card mark_sub).trans z.le
  by_cases e : marks M F U = ∅
  · simp [oneRows,e,w,row_free w e,z]
  have a := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  rw [if_neg e]
  by_cases b : (marks M F U).card ≤ 2
  · rw [if_pos ⟨a,b⟩] at bound₀
    simp only [mem_oneRows,w,true_and]
    split <;> omega
  have eq : (∑ c, rebate M F s O buy U c) = (ready (marks M F U) (veto M F s O buy U)).card := by
    simp only [rebate,show 3 ≤ (marks M F U).card by omega,true_and]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]
  have n : U ∉ oneRows M F := by
    intro l
    have := (mem_oneRows.mp l).2
    omega
  rw [eq,if_neg n]
  rcases (show (marks M F U).card = 3 ∨ (marks M F U).card = 4 by omega) with v|v
  · have := r.three g m sz bound w v
    omega
  rw [r.four w v,card_univ,Fintype.card_fin]
  omega

end Sauer.Anchors
