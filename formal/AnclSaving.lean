import AnclRowCost
import AnclTranche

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
theorem tranche_sum (M : Family α) (u : Finset α → Fin 3 → Family α)
    (buy : Fin 3 → Family α) :
    (∑ c, (tranche M buy u c).card) ≤
      (∑ U ∈ M, ∑ c, (u U c).card) + ∑ c, (buy c).card := by
  rw [sum_comm (s := M) (t := (univ : Finset (Fin 3))),add_comm,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)

omit [DecidableEq α] in
theorem one_cheap {X : Fin 3 → Family α} (b : (∑ c, (X c).card) ≤ 9 * M.card) :
    ∃ c, (X c).card ≤ 3 * M.card := by
  by_contra! h
  have u := sum_le_sum (s := (univ : Finset (Fin 3)))
    (fun c _ => (show 3 * M.card + 1 ≤ (X c).card from h c))
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
  omega

theorem Strategy.three_covers (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows)
    (r : Register M F s O buy) (g : Selects M F s) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) :
    ∃ X : Fin 3 → Family α, (∀ c, Uniform 3 (X c) ∧ Covers F (X c)) ∧
      (∑ c, (X c).card) ≤ 9 * M.card := by
  obtain ⟨f,j⟩ := drops M F s O buy
  choose! u z b using fun U (w : U ∈ M) c => j.receipt t m sz w c
  have a := t.allocating (fun _ w => j.coins t r g m sz bound b w)
  exact ⟨_,fun c => ⟨t.tranche_triples z c,j.covers r g z c⟩,
    (tranche_sum M u buy).trans a⟩

theorem Strategy.cover (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows)
    (r : Register M F s O buy) (g : Selects M F s) (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) : Desired F M 3 := by
  obtain ⟨X,z,b⟩ := t.three_covers r g m sz bound
  obtain ⟨c,h⟩ := one_cheap b
  exact ⟨X c,(z c).1,(z c).2,h⟩

end Sauer.Anchors
