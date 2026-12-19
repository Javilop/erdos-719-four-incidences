import AnclHoles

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
theorem MarkedDrop.empty (j : MarkedDrop M F s O buy f)
    (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows) (r : Register M F s O buy)
    (w : U ∈ M) (l : holes M F O f U c = U) : marks M F U = ∅ := by
  by_contra g
  have n := card_pos.mpr (nonempty_iff_ne_empty.mpr g)
  have a := j.cannot_overflow l
  rcases (show (marks M F U).card = 1 ∨ (marks M F U).card = 2 by omega) with b|b
  · have k := locked w b
    have d := j.all_slots l (lock_live k) rfl
    obtain ⟨_,q,e,_,v,h⟩ := t.repaid c _ d k
    exact h (j.all_slots l e v)
  obtain ⟨d,k,f⟩ := r.group _ w b c
  exact f (j.address (.inr a) (l.symm ▸ k))

theorem MarkedDrop.bank (j : MarkedDrop M F s O buy f)
    (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows) (l : holes M F O f U c = U) : U ∉ guardRows := by
  intro b
  obtain ⟨_,_,p,i,h,k⟩ := t.secured _ b
  exact k c (j.all_slots l i h)

theorem MarkedDrop.fee (j : MarkedDrop M F s O buy f)
    (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows) (r : Register M F s O buy)
    (w : U ∈ M) (z : U.card = 4) :
    (∑ c, clawback M F O f U c) + (if U ∈ guardRows then 1 else 0 : ℕ) ≤ (if marks M F U = ∅ then 1 else 0 : ℕ) := by
  let E := (univ : Finset (Fin 3)).filter fun c => holes M F O f U c = U
  have sum : (∑ c, clawback M F O f U c) = E.card := by
    unfold clawback
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [sum]
  by_cases b : E.Nonempty
  · obtain ⟨c,i⟩ := b
    have a := (mem_filter.mp i).2
    have e := j.empty t r w a
    have g := j.bank t a
    have o : E.card ≤ 1 := by
      apply card_le_one.mpr
      intro c u d v
      exact t.once U w e (by rw [show (slots M F).filter (fun x => atRow x = U) =
        rowVars (slots M F) U from rfl,row_free w e,z]) c d
        (fun _ q f => ⟨j.all_slots (mem_filter.mp u).2 q f,j.all_slots (mem_filter.mp v).2 q f⟩)
    rw [if_neg g,if_pos e]
    omega
  rw [not_nonempty_iff_eq_empty.mp b,card_empty]
  split
  · rename_i h
    rw [if_pos (t.secured _ h).2.1]
  omega

end Sauer.Anchors
