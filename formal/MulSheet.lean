import MulLists

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {s : Panel α} {p q : Slot α}

theorem three_cost (h : T ∈ budget M F p) (e : P ∈ budget M F p)
    (w : Q ∈ budget M F p) (n : T ≠ P) (r : Q ≠ T) (l : Q ≠ P) :
    3 ≤ (budget M F p).card := by
  have g : ({T,P,Q} : Family α) ⊆ budget M F p := by
    simpa only [insert_subset_iff, singleton_subset_iff] using
      (show T ∈ budget M F p ∧ P ∈ budget M F p ∧ Q ∈ budget M F p from ⟨h,e,w⟩)
  exact (card_eq_three.mpr ⟨_,_,_,n,r.symm,l.symm,rfl⟩).ge.trans (card_le_card g)

theorem Selects.no_triple (b : Selects M F s) (m : MaximalSize F M)
    (sz : Uniform k F) (bound : Bounded F M)
    (h : T ∈ roster M F s V) (w : P ∈ roster M F s V)
    (u : Q ∈ roster M F s V) (n : T ≠ P) (r : Q ≠ T) (l : Q ≠ P)
    (e : (s T).1 = (s P).1) (f : (s Q).1 = (s T).1) : False := by
  have a := (b.sender h).1
  have d := (b.beam w e.symm).1.2
  have c := (b.beam u f).1.2
  have g := three_cost a.2 d c n r l
  rcases capacity m sz bound a.1 with h2|⟨t,_⟩
  · omega
  exact b.third m sz bound h w u n r l rfl e.symm t (congrArg Prod.fst f)

def page (M F : Family α) (s : Panel α) (V : Finset α) : Family α :=
  if (marks M F V).card = 4 then roster M F s V else ∅

theorem on_page : T ∈ page M F s V ↔ (marks M F V).card = 4 ∧ T ∈ roster M F s V := by
  unfold page
  split <;> simp_all

theorem page_at (h : T ∈ page M F s V) : (s T).2.1 = V :=
  (on_list.mp (on_page.mp h).2).2.1

theorem page_overlap (h : T ∈ page M F s V) : T ∈ overlap F M :=
  (on_list.mp (on_page.mp h).2).1

theorem page_out (h : T ∈ page M F s V) : (s T).2 ∉ slots M F :=
  (on_list.mp (on_page.mp h).2).2.2

theorem page_size (b : Selects M F s) (m : MaximalSize F M)
    (sz : Uniform k F) (bound : Bounded F M) (V : Finset α) :
    (page M F s V).card ≤ 4 := by
  unfold page
  split
  · rename_i e
    exact (b.list_size m sz bound V).trans e.le
  simp

end Sauer.FourUse
