import AnclAuxiliary

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}

/-- The five-set on a four-marked row. Every external packed row sees
at most two of its points. -/
theorem Anchor.limit (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (i : W ∈ M) (n : W ≠ N) : (W ∩ insert v N).card ≤ 2 := by
  have k := h.first.flip.left.1
  obtain ⟨a,j,l⟩ : ∃ a ∈ N, a ∉ W := vanish
    ((sz _ (m.1 k)).trans (sz _ (m.1 i)).symm) n.symm
  have p := h.crown.atMark a (h.full a j)
  have no := far_bound (sz _ (m.1 i)) (sz _ p.mem) (fun f => n (p.only _ i f))
  have sub : W ∩ insert v N ⊆ W ∩ insert v (N.erase a) := by
    intro x g
    simp only [mem_inter,mem_insert,mem_erase] at g ⊢
    grind
  exact (card_le_card sub).trans no

theorem Anchor.far (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) : v ∉ U := by
  intro i
  have k := h.limit m sz h.first.left.1 h.diff
  have s : insert v (U ∩ N) ⊆ U ∩ insert v N :=
    subset_inter (insert_subset i inter_subset_left) (insert_subset (mem_insert_self _ _)
      (inter_subset_right.trans (subset_insert _ _)))
  have g := (card_le_card s).trans k
  rw [card_insert_of_notMem (fun x => h.crown.out (mem_inter.mp x).2),
    (h.enter m sz).2.2] at g
  omega

theorem Anchor.atTarget (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) : ∃ a w, Owner N C a w ∧ w ≠ v := by
  obtain ⟨a,w,o⟩ := Sauer.Exchanges.Triples.outside m sz h.first.flip.left.1
    h.first.member h.first.outside h.first.flip.left.2
  refine ⟨a,w,o,?_⟩
  intro k
  have j := h.atC.mem.mp o.fresh
  exact j.elim (fun f => o.new (f.symm ▸ (h.enter m sz).1))
    (fun z => h.far m sz (k ▸ z.2))

theorem Anchor.choose (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (i : a ∈ U ∩ N) :
    Offer M F U N C (insert v (N.erase a)) := by
  obtain ⟨b,w,o,g⟩ := h.atTarget m sz
  have e : b ≠ a := fun k => o.not_hole (k.symm ▸ (common_two m sz h.first h.diff).2 i)
  have j := h.full a (mem_inter.mp i).2
  exact ⟨h.first,h.crown.atMark a j,apart o ⟨mark_sub j,h.crown.out,rfl⟩ e g⟩

theorem Anchor.free (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (hc : H.card = 4) (f : ¬Touch H N) :
    ∃ a ∈ N, Offer M F U N C (insert v (N.erase a)) ∧
      ¬Touch H (insert v (N.erase a)) := by
  obtain ⟨b,w,o,g⟩ := h.atTarget m sz
  have n4 := sz _ (m.1 h.first.flip.left.1)
  have find : ∃ a ∈ N, b ≠ a ∧ ¬Touch H (insert v (N.erase a)) := by
    by_cases z : ∃ k ∈ N, Touch H (insert v (N.erase k))
    · obtain ⟨k,i,u⟩ := z
      have ow : Owner N (insert v (N.erase k)) k v := ⟨i,h.crown.out,rfl⟩
      have size := (blocker n4 hc ow f u).2.2
      obtain ⟨a,j,e⟩ : ∃ a ∈ H ∩ N, b ≠ a := by
        by_contra! no
        have sub : H ∩ N ⊆ {b} := fun a k => mem_singleton.mpr (no _ k).symm
        have := card_le_card sub
        rw [size,card_singleton] at this
        omega
      obtain ⟨p,q⟩ := mem_inter.mp j
      exact ⟨a,q,e,avoid_owner n4 hc ⟨q,h.crown.out,rfl⟩ f p⟩
    obtain ⟨a,j,e⟩ : ∃ a ∈ N, b ≠ a := by
      by_contra! no
      have sub : N ⊆ {b} := fun a k => mem_singleton.mpr (no _ k).symm
      have := card_le_card sub
      rw [n4,card_singleton] at this
      omega
    exact ⟨a,j,e,fun k => z ⟨_,j,k⟩⟩
  obtain ⟨a,j,e,d⟩ := find
  exact ⟨a,j,⟨h.first,h.crown.atMark a (h.full _ j),
    apart o ⟨j,h.crown.out,rfl⟩ e g⟩,d⟩

end Sauer.Anchors
