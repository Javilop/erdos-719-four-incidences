import MulLoom

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}


variable {p q r t l : Slot α}
variable {w : Loom α}

omit [DecidableEq α] in
theorem unique_end {a b : Slot α} (e : duo a b p q) (f : duo a b p r) : q = r := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases f with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    first | rfl | exact j | exact j.symm

theorem Tie.only (b : Sound M F w) (i : Tie M F w T p q) (j : Tie M F w T p r) :
    q = r := by
  rcases i with a|a|⟨V,P,a⟩ <;> rcases j with e|e|⟨U,Q,e⟩
  · exact unique_end a.2 e.2
  · exact ((mem_overlap.mp e.1).2.1 a.1.1).elim
  · exact ((mem_overlap.mp (page_overlap (trail_page b e).1)).2.1 a.1.1).elim
  · exact ((mem_overlap.mp a.1).2.1 e.1.1).elim
  · exact unique_end a.2.2 e.2.2
  · exact (page_out (trail_page b e).1 a.2.1).elim
  · exact ((mem_overlap.mp (page_overlap (trail_page b a).1)).2.1 e.1.1).elim
  · exact (page_out (trail_page b a).1 e.2.1).elim
  · have eq := (page_at (trail_page b a).1).symm.trans (page_at (trail_page b e).1)
    subst U
    have d := (b.routes V).only a.1 e.1
    rw [a.2.2,e.2.2,d]

theorem Tie.different (b : Sound M F w) (i : Tie M F w T p q) : p ≠ q := by
  rcases i with a|a|⟨V,P,a⟩
  · exact (a.in_clan b).2.2
  · exact fun e => (a.supplies b).2.2 (congrArg Prod.fst e)
  exact (trail_page b a).2.2

def tokens (M F : Family α) (p : Slot α) : Family α :=
  if (marks M F p.1).card = 2 then insert p.1 (budget M F p) else budget M F p

theorem budget_tokens : budget M F p ⊆ tokens M F p := by
  unfold tokens
  split
  · exact subset_insert _ _
  exact Subset.rfl

theorem Tie.token (b : Sound M F w) (i : Tie M F w T p q) : T ∈ tokens M F p := by
  rcases i with a|a|⟨V,P,a⟩
  · have e := (a.in_clan b).1.2
    have j : (marks M F p.1).card = 2 := by rw [e];exact a.1.2
    rw [tokens,if_pos j,e]
    exact mem_insert_self _ _
  · exact budget_tokens (a.supplies b).1.2
  exact budget_tokens (trail_supply b a).1.2

theorem tokens_size (m : MaximalSize F M) (sz : Uniform k F) (bound : Bounded F M)
    (h : p ∈ slots M F) : (tokens M F p).card ≤ 3 := by
  unfold tokens
  split
  · rename_i e
    have g := two_only m sz bound h e.ge
    exact (card_insert_le _ _).trans (by omega)
  exact card_cap m sz bound h

end Sauer.FourUse
