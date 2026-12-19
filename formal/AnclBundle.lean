import AnclPayments

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- Grouping by the common face. If each member spends at most
one colour their union costs at most the group size. Otherwise
one member saves an extra omission, including at group size two. -/
theorem grouped_budget {ι : Type*} (P : Finset ι) (q : ι → Finset β)
    (deny : β → Option (Fin 3)) (n : 2 ≤ P.card)
    (s : ∀ i ∈ P, (q i).Nonempty) :
    4*P.card + (P.biUnion fun i => purchases (q i) deny).card ≤
    (∑ i ∈ P, (payable (q i) deny).card) + 3*P.card := by
  let T (i : ι) := purchases (q i) deny
  have b (i) (j : i ∈ P) := payable_size (s _ j) deny
  by_cases e : ∀ i ∈ P, (T i).card ≤ 1
  · have size : (P.biUnion T).card ≤ ∑ _i ∈ P, 1 :=
      card_biUnion_le.trans (sum_le_sum e)
    have low : (∑ _i ∈ P, 2) ≤ ∑ i ∈ P, (payable (q i) deny).card :=
      sum_le_sum b
    simp only [sum_const,smul_eq_mul,mul_one] at size low
    change 4*P.card + (P.biUnion T).card ≤ _
    omega
  push Not at e
  obtain ⟨i,j,k⟩ := e
  have g : (payable (q i) deny).card = 3 :=
    (paid_or_all (q i) deny).resolve_left k.not_ge
  have low : (∑ _i ∈ P, 2) < ∑ i ∈ P, (payable (q i) deny).card :=
    sum_lt_sum b ⟨i,j,g.symm ▸ (by decide : 2 < 3)⟩
  have size := ceiling3 (P.biUnion T)
  simp only [sum_const,smul_eq_mul] at low
  change 4*P.card + (P.biUnion T).card ≤ _
  omega

/-- Across three covers any saving of three per packed member
puts one of the covers within the required budget. -/
theorem average (m : ℕ) (cost : Fin 3 → ℕ)
    (h : (∑ i, cost i) + 3*m ≤ 12*m) : ∃ i, cost i ≤ 3*m := by
  by_contra! n
  have t : (∑ _i : Fin 3, 3*m) < ∑ i, cost i :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => n i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  omega

end Sauer.Anchors
