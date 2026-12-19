import AnclSlopeAll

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

/-- The two exchange members together meet all three private
replacements. The three distinct tails cannot all lie outside R,
since each exchange member adds only one point to R. -/
theorem Duel.slope_trace (p : Duel M F U B I e d tail wing W R Y H)
    (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M) (sz : Uniform 4 F)
    (off : ¬insert x B ⊆ Y) (skip : ¬insert x B ⊆ H) :
    R = insert x (I.image tail) ∧ ∃ b ∈ B, b ∈ Y := by
  obtain ⟨⟨i,u,l⟩,j,v,t⟩ := p.slope_both q m sz off skip
  have g := t.resolve_left (p.slope_no_root q m sz off skip v)
  have y4 := sz _ p.right.bridge.member
  have h4 := sz _ p.right.privateAt.mem
  obtain ⟨xy,_,_,b,tb,yb⟩ := q.parts m sz u y4 l off (p.external u).1
  obtain ⟨xh,_,_,c,tc,hc⟩ := q.parts m sz v h4 g skip (p.external v).2.1
  have xr := p.right.meet_row m sz (mem_inter.mpr ⟨xy,xh⟩)
  have all (k) (w : k ∈ I) : tail k ∈ Y ∨ tail k ∈ H := by
    rcases p.block k w with a|a|a
    · exact .inl (q.parts m sz w y4 a off (p.external w).1).2.1
    · exact (p.slope_no_root q m sz off skip w a).elim
    exact .inr (q.parts m sz w h4 a skip (p.external w).2.1).2.1
  have size : (I.image tail).card = 3 := by rw [card_image_of_injOn p.inj,p.three]
  obtain ⟨k,w,kr⟩ : ∃ k ∈ I, tail k ∈ R := by
    by_contra! deny
    have sub : I.image tail ⊆ (Y \ R) ∪ (H \ R) := by
      refine image_subset_iff.mpr ?_
      intro k a
      exact (all k a).elim (fun h => mem_union_left _ (mem_sdiff.mpr ⟨h,deny _ a⟩))
        (fun h => mem_union_right _ (mem_sdiff.mpr ⟨h,deny _ a⟩))
    have low := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add p.right.bridge.flip.left.2.2 p.right.privateAt.hit.2))
    rw [size] at low
    omega
  have r4 := sz _ (m.1 p.right.bridge.flip.left.1)
  have no (a) (a₀ : a ∈ B) : a ∉ R := by
    intro ar
    have clash := tri_bar p.two r4 a₀ ar xr kr q.off (p.foreign w).2.1 (q.no_tail _ w)
    exact (p.external w).2.2.2.1 (by rw [q.formula _ w];exact clash)
  have sub : I.image tail ⊆ R := by
    refine image_subset_iff.mpr ?_
    intro z z₀
    exact (all z z₀).elim
      (fun a => p.right.bridge.flip.left.2.symm.keep yb (no _ tb) a
        (fun k => (p.foreign z₀).2.1 (k.symm ▸ tb)))
      (fun a => p.right.privateAt.hit.symm.keep hc (no _ tc) a
        (fun k => (p.foreign z₀).2.1 (k.symm ▸ tc)))
  have out : x ∉ I.image tail := by
    intro a
    obtain ⟨z,z₀,k⟩ := mem_image.mp a
    exact q.no_tail _ z₀ k.symm
  exact ⟨(eq_of_subset_of_card_le (insert_subset xr sub)
    (by rw [r4,card_insert_of_notMem out,size])).symm,b,tb,yb⟩

end Sauer.Anchors
