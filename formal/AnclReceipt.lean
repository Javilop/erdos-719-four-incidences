import AnclRestore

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
theorem MarkedDrop.delta (j : MarkedDrop M F s O buy f)
    (i : O c ⊆ slots M F) (U) :
    (rowVars (O c) U).card + rebate M F s O buy U c +
      (if (f U c).card = 2 then 1 else 0 : ℕ) ≤ (holes M F O f U c).card := by
  rw [j.count]
  have low : (rowVars (O c) U).card ≤ (freeDrop M F O U c).card +
      if keySlot M F U ∈ O c then 1 else 0 := row_le i U
  unfold rebate
  by_cases h : (marks M F U).card ≤ 2
  · have g := j.modest U c h
    by_cases v : keySlot M F U ∈ O c
    · have n := card_pos.mpr (key_live (i v)).1
      rw [if_pos v] at g low
      rw [g,if_neg (by omega : ¬(3 ≤ (marks M F U).card ∧ c ∈ ready (marks M F U) (veto M F s O buy U)))]
      split_ifs <;> omega
    rw [if_neg v] at g low
    simp only [g,card_empty,show ¬3 ≤ (marks M F U).card by omega,false_and,if_false,show ¬(0:ℕ) = 2 by decide]
    exact (by omega)
  have n : keySlot M F U ∉ O c := fun v => h (key_live (i v)).2
  rw [if_neg n] at low
  have e : 3 ≤ (marks M F U).card := by omega
  rw [j.pair U c e]
  by_cases k : c ∈ ready (marks M F U) (veto M F s O buy U)
  · simp only [e,true_and,if_pos k,if_true]
    omega
  simp only [e,true_and,if_neg k,show ¬(0:ℕ) = 2 by decide,if_false]
  omega

/-- A single row and color, including private members and a triple for
each contact whose index did not enter the omission set. -/
structure Receipt (M F : Family α) (O : Fin 3 → Finset (Slot α)) (buy : Fin 3 → Family α)
    (f : Finset α → Fin 3 → Finset α) (U : Finset α) (c : Fin 3) (C : Family α) : Prop where
  triples : Uniform 3 C
  row : Pays C U
  priv : ∀ T, Private M F U T → Pays (buy c ∪ C) T
  retained : kept U (holes M F O f U c) ⊆ C

theorem MarkedDrop.receipt (j : MarkedDrop M F s O buy f)
    (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows) (m : MaximalSize F M) (sz : Uniform 4 F) (w : U ∈ M) (c : Fin 3) :
    ∃ C : Family α, Receipt M F O buy f U c C ∧
      C.card + (rowVars (O c) U).card + rebate M F s O buy U c ≤ 4 + clawback M F O f U c := by
  obtain ⟨C,u,a,b,g⟩ := restore (sz _ (m.1 w)) (j.holes_sub (c := c) (U := U))
  obtain ⟨X,l,n,p⟩ := j.redress t m sz w c
  have d := j.delta (t.inside c) U
  have v := card_union_le C X
  unfold clawback
  refine ⟨C ∪ X,⟨?_,a.mono subset_union_left,?_,b.trans subset_union_left⟩,by omega⟩
  · intro T i
    exact (mem_union.mp i).elim (u _) (l _)
  intro T q
  by_cases e : Pays (kept U (holes M F O f U c)) T
  · exact e.mono (b.trans (subset_union_left.trans subset_union_right))
  obtain ⟨d,y,o⟩ := Sauer.Exchanges.Triples.outside m sz w q.mem q.out q.hit
  have h := marked.mpr ⟨o.hole,T,q,o.not_hole⟩
  have i := (j.at_mark h).mp (lost o e)
  exact (p _ q _ i _ o).mono (union_subset subset_union_left
    (subset_union_right.trans subset_union_right))

end Sauer.Anchors
