import AnclRefund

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
/-- Retain all the uncut triples. If a row has lost every triple, restore
one arbitrarily. No other change is made to any omission decision. -/
theorem restore (z : U.card = 4) (sub : A ⊆ U) :
    ∃ C : Family α, Uniform 3 C ∧ Pays C U ∧ kept U A ⊆ C ∧
      C.card + A.card ≤ 4 + if A = U then 1 else 0 := by
  by_cases e : A = U
  · subst A
    obtain ⟨d,i⟩ := card_pos.mp (show 0 < U.card by omega)
    refine ⟨{U.erase d},?_,⟨_,mem_singleton_self _,erase_subset _ _⟩,?_,?_⟩
    · intro T t
      obtain rfl := mem_singleton.mp t
      rw [card_erase_of_mem i,z]
    · simp [kept]
    simp [z]
  have low : A.card ≤ 3 := by
    have d := card_lt_card (show A ⊂ U from Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)
    omega
  obtain ⟨a,b,c⟩ := keep_size (r := 3) z sub low
  exact ⟨_,a,b,Subset.rfl,by rw [if_neg e];exact c⟩

theorem private_pair (m : MaximalSize F M) (sz : Uniform 4 F) (w : U ∈ M)
    (h : A ⊆ marks M F U) (n : A.card = 2) :
    ∃ X : Family α, Uniform 3 X ∧ X.card ≤ 1 ∧
      ∀ T, Private M F U T → ∀ d ∈ A, ∀ y, Owner U T d y → Pays X T := by
  have two : 2 ≤ (marks M F U).card := n ▸ card_le_card h
  obtain ⟨y,k⟩ := top_exists m sz w two
  obtain ⟨X,u,q,v⟩ := top_cover (r := 3) (sz _ (m.1 w)) k.out
    (show A ⊆ insert y U from h.trans (mark_sub.trans (subset_insert _ _)))
  refine ⟨X,u,by omega,?_⟩
  intro T a d i z g
  obtain ⟨P,b,j⟩ := k.get (h i)
  have e := a.unique m w b sz two g.hole g.not_hole j.not_hole
  rw [e,← slice j]
  exact q _ i

theorem MarkedDrop.redress (j : MarkedDrop M F s O buy f)
    (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows) (m : MaximalSize F M) (sz : Uniform 4 F) (w : U ∈ M) (c : Fin 3) :
    ∃ X : Family α, Uniform 3 X ∧ X.card ≤ (if (f U c).card = 2 then 1 else 0 : ℕ) ∧
      ∀ T, Private M F U T → ∀ d ∈ f U c, ∀ y, Owner U T d y → Pays (buy c ∪ X) T := by
  by_cases b : (f U c).card = 2
  · obtain ⟨X,u,k,q⟩ := private_pair m sz w (j.subset _ _) b
    rw [if_pos b]
    exact ⟨X,u,k,fun T a d i y g => (q _ a d i y g).mono subset_union_right⟩
  refine ⟨∅,by simp [Uniform],by simp [b],?_⟩
  intro T a d i y g
  have w₁ := j.small U c
  have w₂ := card_pos.mpr (show (f U c).Nonempty from ⟨d,i⟩)
  have l : (marks M F U).card ≤ 2 := by
    by_contra! p
    have n := j.pair U c p
    split at n <;> omega
  rw [j.modest U c l] at i
  split at i
  · rename_i h
    have n := j.modest U c l
    rw [if_pos h] at n
    have e : (marks M F U).card = 1 := by rw [← n];omega
    obtain ⟨v,_⟩ := t.repaid c _ h (locked w e)
    exact (Pays.mono (v.purchased a)) subset_union_left
  exact (notMem_empty _ i).elim

end Sauer.Anchors
