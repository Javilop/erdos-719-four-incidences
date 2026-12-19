import AnclFunctional
import LinkFraction

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- Weighted balancing, with no integral flow. Choose one representative
per row using fractional Hall and join it to any other supported column
of that row. The resulting directed graph has outdegree at most one. -/
theorem balance {ι : Type*} (P : Finset ι) (V : Finset β) (w : ι → β → ℕ)
    {d : ℕ} (p : 0 < d)
    (rows : ∀ i ∈ P, d ≤ ∑ j ∈ V, w i j)
    (cols : ∀ j ∈ V, (∑ i ∈ P, w i j) ≤ d)
    (small : ∀ i ∈ P, ∀ j ∈ V, w i j < d) :
    ∃ c : β → Fin 3, ∀ i ∈ P, ∃ a ∈ V, ∃ b ∈ V,
      0 < w i a ∧ 0 < w i b ∧ c a ≠ c b := by
  classical
  obtain ⟨f,inj,h⟩ := Sauer.Switches.fractional p P V w rows cols
  have two (i : ↥P) : ∃ b ∈ V, 0 < w i b ∧ f i ≠ b := by
    by_contra! e
    have low := rows _ i.property
    have hi := small _ i.property _ (h i).1
    have sum : (∑ j ∈ V, w i j) = w i (f i) := by
      apply sum_eq_single_of_mem _ (h i).1
      intro b j n
      by_contra z
      exact n (e b j (Nat.pos_of_ne_zero z)).symm
    rw [sum] at low
    exact hi.not_ge low
  choose g k q r using two
  let R (a b : β) := ∃ i : ↥P, f i = a ∧ g i = b
  have ir (x) (_ : x ∈ V) : ¬R x x := by
    rintro ⟨i,u,v⟩
    exact r _ (u.trans v.symm)
  have bd (x) (_ : x ∈ V) : (neighbors V R x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y a z b
    obtain ⟨i,u,l⟩ := (mem_neighbors.mp a).2
    obtain ⟨j,v,m⟩ := (mem_neighbors.mp b).2
    exact l.symm.trans ((congrArg g (inj (u.trans v.symm))).trans m)
  obtain ⟨c,ok⟩ := functional V R ir bd
  refine ⟨c,?_⟩
  intro i u
  let t : ↥P := ⟨i,u⟩
  exact ⟨_,(h t).1,_,k t,(h t).2,q t,ok _ (h t).1 _ (k t) (.inl ⟨t,rfl,rfl⟩)⟩

theorem balance_pairs {ι : Type*} (P : Finset ι) (V : Finset β) (w : ι → β → ℕ)
    (rows : ∀ i ∈ P, (∑ j ∈ V, w i j) = 4)
    (cols : ∀ j ∈ V, (∑ i ∈ P, w i j) ≤ 4)
    (small : ∀ i ∈ P, ∀ j ∈ V, w i j ≤ 2) :
    ∃ c : β → Fin 3, ∀ i ∈ P, ∃ a ∈ V, ∃ b ∈ V,
      0 < w i a ∧ 0 < w i b ∧ c a ≠ c b :=
  balance P V w (d := 4) (by decide) (fun _ i => (rows _ i).ge) cols
    (fun _ i _ j => (small _ i _ j).trans_lt (by decide))

end Sauer.Anchors
