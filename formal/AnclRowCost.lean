import AnclReceipt
import AnclRowFunds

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
theorem MarkedDrop.coins (j : MarkedDrop M F s O buy f)
    (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows) (r : Register M F s O buy) (g : Selects M F s)
    (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) (b : ∀ U ∈ M, ∀ c, (u U c).card + (rowVars (O c) U).card + rebate M F s O buy U c ≤ 4 + clawback M F O f U c)
    (w : U ∈ M) : (∑ c, (u U c).card) + (∑ c, (rowVars (O c) U).card) +
      (if U ∈ guardRows then 1 else 0 : ℕ) + (if U ∈ oneRows M F then 1 else 0 : ℕ) ≤
      9 + (rowVars (slots M F) U).card := by
  have a := j.fee t r w (sz _ (m.1 w))
  have d := r.budget g m sz bound w
  have k := sum_le_sum (s := (univ : Finset (Fin 3))) (fun c _ => b U w c)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at k
  omega

theorem one_sum (e : K ⊆ M) :
    (∑ U ∈ M, if U ∈ K then 1 else 0 : ℕ) = K.card := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr e]

theorem Strategy.allocating (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows)
    (b : ∀ U ∈ M, (∑ c, (u U c).card) + (∑ c, (rowVars (O c) U).card) +
      (if U ∈ guardRows then 1 else 0 : ℕ) + (if U ∈ oneRows M F then 1 else 0 : ℕ) ≤
      9 + (rowVars (slots M F) U).card) :
    (∑ U ∈ M, ∑ c, (u U c).card) + (∑ c, (buy c).card) ≤
      9 * M.card := by
  have g : guardRows ⊆ M := fun _ i => (t.secured _ i).1
  have v : oneRows M F ⊆ M := fun _ i => (mem_oneRows.mp i).1
  have d := sum_le_sum b
  simp only [sum_add_distrib,sum_const,smul_eq_mul,one_sum g,one_sum v] at d
  rw [row_total (Subset.rfl : slots M F ⊆ slots M F),
    sum_comm (s := M) (t := (univ : Finset (Fin 3)))
      (f := fun U c => (rowVars (O c) U).card)] at d
  have change (c) := row_total (t.inside c)
  simp_rw [change] at d
  have q := t.total
  rw [lock_count] at q
  omega

end Sauer.Anchors
