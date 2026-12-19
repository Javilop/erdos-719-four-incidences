import AnclRecords

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- With three marks a recorded variable can forbid at most one colour.
Two failing colours would need disjoint pairs of marks. -/
theorem ready_three {u : β → Fin 3 → Prop} (n : Q.card = 3)
    (low : ∀ x ∈ Q, ∀ c d, u x c → u x d → c = d) : 2 ≤ (ready Q u).card := by
  classical
  have t : ((univ : Finset (Fin 3)) \ ready Q u).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro c i d j
    by_contra f
    have a := mt mem_ready.mpr (mem_sdiff.mp i).2
    have b := mt mem_ready.mpr (mem_sdiff.mp j).2
    have sep : Disjoint (refused Q u c) (refused Q u d) := by
      refine disjoint_left.mpr ?_
      intro x k m
      exact f (low _ (mem_refused.mp k).1 _ _ (mem_refused.mp k).2 (mem_refused.mp m).2)
    have sub : refused Q u c ∪ refused Q u d ⊆ Q :=
      union_subset (fun _ z => (mem_refused.mp z).1) (fun _ z => (mem_refused.mp z).1)
    have q := card_le_card sub
    rw [card_union_of_disjoint sep] at q
    omega
  have h := card_sdiff_add_card_eq_card (subset_univ (ready Q u))
  simp only [card_univ,Fintype.card_fin] at h
  omega

/-- Two blocks of at most one refusal each. A singleton may be used
as the second block when only three records are present. -/
theorem ready_blocks [DecidableEq β] {u : β → Fin 3 → Prop} (n : Q.card = 4)
    (blocks : ∀ c, ∃ A B : Finset β, refused Q u c ⊆ A ∪ B ∧
      (∀ x ∈ A, ∀ y ∈ A, u x c → u y c → x = y) ∧
      (∀ x ∈ B, ∀ y ∈ B, u x c → u y c → x = y)) :
    ready Q u = univ := by
  classical
  apply ready_four n
  intro c
  obtain ⟨A,B,w,l,r⟩ := blocks c
  have small (C : Finset β) (g : ∀ x ∈ C, ∀ y ∈ C, u x c → u y c → x = y) :
      (refused Q u c ∩ C).card ≤ 1 := by
    apply card_le_one.mpr
    intro x h y k
    exact g _ (mem_inter.mp h).2 _ (mem_inter.mp k).2
      (mem_refused.mp (mem_inter.mp h).1).2 (mem_refused.mp (mem_inter.mp k).1).2
  have s : refused Q u c ⊆ (refused Q u c ∩ A) ∪ (refused Q u c ∩ B) := by
    intro x k
    exact (mem_union.mp (w k)).elim (fun i => mem_union_left _ (mem_inter.mpr ⟨k,i⟩))
      (fun i => mem_union_right _ (mem_inter.mpr ⟨k,i⟩))
  exact (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add (small A l) (small B r)))

end Sauer.Anchors
