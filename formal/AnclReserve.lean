import AnclCrown

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}

/-- The anchor must be unmarked. -/
theorem Anchor.empty (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) : marks M F U = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b i
  obtain ⟨H,z,p,o⟩ := one_mark m sz h.first.left.1 i
  have n : b ≠ d := fun k => h.unmarked (k ▸ i)
  have f : ¬Touch H N := fun g => h.diff (p.only _ h.first.flip.left.1 g.symm).symm
  have eq {C D : Finset α} {t u}
      (a : Anchor M F U N C D d t u v) : z = t := by
    by_contra e
    obtain ⟨b,_,offer,q⟩ := a.free m sz (sz _ p.mem) f
    exact q (a.first.law m p offer.privateAt (apart o a.atC n e)
      (fun l => offer.clear l.symm))
  exact h.two ((eq h).symm.trans (eq h.flip))

theorem common_at_three (n : U.card = 4) (p : (H ∩ U).card = 2)
    (q : (U ∩ N).card = 2) (d₀ : d ∈ U) (d₁ : d ∉ H) (d₂ : d ∉ N) :
    ∃ a ∈ U ∩ N, a ∈ H := by
  by_contra! e
  have sep : Disjoint (H ∩ U) (U ∩ N) :=
    disjoint_left.mpr fun _ l i => e _ i (mem_inter.mp l).1
  have s : H ∩ U ∪ U ∩ N ⊆ U.erase d := by
    intro x g
    simp only [mem_union,mem_inter,mem_erase] at g ⊢
    grind
  have := card_le_card s
  rw [card_union_of_disjoint sep,p,q,card_erase_of_mem d₀,n] at this
  omega

theorem Anchor.one_clear (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (hc : H.card = 4) (f : ¬Touch H U) (g : ¬Touch H N) :
    ¬Touch C H ∨ ¬Touch D H := by
  by_contra! z
  have u4 := sz _ (m.1 h.first.left.1)
  have n4 := sz _ (m.1 h.first.flip.left.1)
  obtain ⟨i,p,k⟩ := blocker u4 hc h.atC f z.1.symm
  have j := (blocker u4 hc h.atD f z.2.symm).1
  obtain ⟨a,r,l⟩ := common_at_three u4 k (h.enter m sz).2.2 h.atC.hole p (h.enter m sz).2.1
  obtain ⟨x,y⟩ := mem_inter.mp r
  have ne : t ≠ a := fun e => h.atC.new (e.symm ▸ x)
  have nf : u ≠ a := fun e => h.atD.new (e.symm ▸ x)
  have stem : ({t,u,a} : Finset α) ⊆ H ∩ N :=
    insert_subset (mem_inter.mpr ⟨i,(h.enter m sz).1⟩)
      (insert_subset (mem_inter.mpr ⟨j,(h.flip.enter m sz).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨l,y⟩)))
  have := (card_le_card stem).trans (far_bound hc n4 g)
  rw [card_insert_of_notMem (by simp [h.two,ne]),card_insert_of_notMem (by simp [nf]),
    card_singleton] at this
  omega

end Sauer.Anchors
