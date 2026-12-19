import AnclFreed
import AnclNear

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}

/-- A row or connector outside the central pair B. -/
def bar (B : Finset α) (i j : α) := insert j (insert i B)

theorem mem_bar : x ∈ bar B i j ↔ x = j ∨ x = i ∨ x ∈ B := by
  simp only [bar,mem_insert]

theorem bar_symm (B : Finset α) (i j : α) : bar B i j = bar B j i := insert_comm _ _ _

/-- A three-position source with external indices from I. Each
member of I supplies an exchange, and the supporting rows have
pairwise disjoint exterior pairs. -/
structure Source (M F : Family α) (U B I : Finset α) (e d : α)
    (tail : α → α) (wing : α → Finset α) : Prop where
  two : B.card = 2
  three : I.card = 3
  root : U = bar B e d
  first : e ∉ B
  last : d ∉ insert e B
  index : ∀ i ∈ I, i ∉ U
  outer : ∀ i ∈ I, tail i ∉ U
  side : ∀ i ∈ I, tail i ∉ I
  inj : Set.InjOn tail I
  offer : ∀ i ∈ I, Offer M F U (bar B i (tail i)) (bar B e i) (wing i)
  link : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    Connector M F (bar B i (tail i)) (bar B j (tail j)) (bar B i j)

theorem Source.member (q : Source M F U B I e d tail wing) : U ∈ M := by
  obtain ⟨i,u⟩ := card_pos.mp (show 0 < I.card by rw [q.three];decide)
  exact (q.offer _ u).bridge.left.1

theorem Source.row (q : Source M F U B I e d tail wing) (u : i ∈ I) :
    bar B i (tail i) ∈ M := (q.offer _ u).bridge.flip.left.1

theorem Source.core (q : Source M F U B I e d tail wing) : B ⊆ U := by
  rw [q.root]
  exact fun _ i => mem_bar.mpr (.inr (.inr i))

theorem Source.root_tip (q : Source M F U B I e d tail wing) : e ∈ U ∧ d ∈ U ∧ d ≠ e ∧ d ∉ B := by
  rw [q.root]
  have k := q.last
  rw [mem_insert,not_or] at k
  exact ⟨mem_bar.mpr (.inr (.inl rfl)),mem_bar.mpr (.inl rfl),k⟩

theorem Source.wing_free (q : Source M F U B I e d tail wing) (u : i ∈ I) :
    bar B i (tail i) ≠ U := fun l =>
  q.index _ u (l ▸ (mem_bar.mpr (.inr (.inl rfl)) : i ∈ bar B i (tail i)))

theorem Source.foreign (q : Source M F U B I e d tail wing) (u : i ∈ I) :
    i ∉ B ∧ tail i ∉ B ∧ tail i ≠ i :=
  ⟨fun p => q.index _ u (q.core p),fun p => q.outer _ u (q.core p),
    fun l => q.side _ u (l.symm ▸ u)⟩

theorem Source.cross (q : Source M F U B I e d tail wing)
    (u : i ∈ I) (v : j ∈ I) (n : i ≠ j) :
    i ≠ tail j ∧ tail i ≠ j ∧ tail i ≠ tail j :=
  ⟨fun k => q.side _ v (k ▸ u),fun k => q.side _ u (k.symm ▸ v),fun t => n (q.inj u v t)⟩

theorem Source.join (q : Source M F U B I e d tail wing) (u : i ∈ I) :
    Owner U (bar B e i) d i := by
  refine ⟨q.root_tip.2.1,q.index _ u,?_⟩
  rw [q.root,bar,bar,erase_insert q.last]

theorem Source.opp (q : Source M F U B I e d tail wing) (u : i ∈ I) :
    Owner (bar B i (tail i)) (bar B e i) (tail i) e := by
  have n : tail i ∉ insert i B := by
    simp only [mem_insert,not_or]
    exact ⟨(q.foreign u).2.2,(q.foreign u).2.1⟩
  refine ⟨mem_bar.mpr (.inl rfl),?_,?_⟩
  · intro l
    exact (mem_bar.mp l).elim (fun k => q.outer _ u (k ▸ q.root_tip.1))
      (fun p => p.elim (fun k => q.index _ u (k ▸ q.root_tip.1)) q.first)
  rw [bar_symm B e i,bar,bar,erase_insert n]

end Sauer.Anchors
