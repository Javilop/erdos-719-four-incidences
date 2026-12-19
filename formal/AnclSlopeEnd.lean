import AnclSlopeTrace

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}
variable {step pigment : α → α}
open Sauer.Products

/-- The exceptional supporting row is unique. Its parent W meets
the common face in exactly one point, so no connector from W can
contain the face. -/
theorem Duel.slope_bound (p : Duel M F U B I e d tail wing W R Y H)
    (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M) (sz : Uniform 4 F)
    (off : ¬insert x B ⊆ Y) (skip : ¬insert x B ⊆ H) :
    R = insert x (I.image tail) ∧ (W ∩ insert x B).card = 1 := by
  obtain ⟨eq,b,t,g⟩ := p.slope_trace q m sz off skip
  have cut : Disjoint U R := by
    rw [eq]
    refine disjoint_left.mpr ?_
    intro z f un
    rcases mem_insert.mp un with rfl|a
    · exact q.out f
    obtain ⟨i,u,rfl⟩ := mem_image.mp a
    exact p.outer _ u f
  obtain ⟨a,h,ay⟩ := p.on_root
  obtain ⟨aw,au⟩ := mem_inter.mp h
  have ab := p.right.bridge.flip.left.2.symm.unique ay (disjoint_left.mp cut au)
    g (disjoint_left.mp cut (p.core t))
  have bw := ab ▸ aw
  have low := card_pos.mpr (show (W ∩ insert x B).Nonempty from
    ⟨b,mem_inter.mpr ⟨bw,mem_insert_of_mem t⟩⟩)
  obtain ⟨i,u,k⟩ : ∃ i ∈ I, tail i ∈ W := by
    by_contra! deny
    have sub : W ∩ R ⊆ {x} := by
      intro i g
      obtain ⟨i₀,i₁⟩ := mem_inter.mp g
      rw [eq] at i₁
      apply mem_singleton.mpr
      refine (mem_insert.mp i₁).resolve_right ?_
      intro l
      obtain ⟨a,h,rfl⟩ := mem_image.mp l
      exact deny _ h i₀
    have n := card_le_card sub
    rw [(common_two m sz p.right.bridge p.pair).1,card_singleton] at n
    omega
  have no : tail i ∉ insert x B := by simp [(q.no_tail _ u).symm,(p.foreign u).2.1]
  have sub : W ∩ insert x B ⊂ W ∩ wing i := by
    rw [q.formula _ u,bar]
    refine ⟨inter_subset_inter Subset.rfl (subset_insert _ _),?_⟩
    exact fun h => no (mem_inter.mp (h (mem_inter.mpr ⟨k,mem_insert_self _ _⟩))).2
  have high := (card_lt_card sub).trans_le (far_bound (sz _ (m.1 p.right.bridge.left.1))
    (sz _ (p.offer _ u).privateAt.mem) (p.external u).2.2.2.2)
  exact ⟨eq,by omega⟩

theorem single_join (hs : A.card = 3) (q : (W ∩ A).card ≤ 1) (w : Touch W Y) :
    ¬A ⊆ Y := by
  intro t
  have sub : A \ W ⊆ Y \ W := fun _ h => mem_sdiff.mpr
    ⟨t (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have k := (card_le_card sub).trans w.2
  have := card_sdiff_add_card_inter A W
  rw [inter_comm] at this
  omega

end Sauer.Anchors
