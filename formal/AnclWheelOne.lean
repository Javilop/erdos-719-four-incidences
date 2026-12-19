import AnclWheel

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

/-- Each absent index forces its own tail. All three representatives
are distinct and external to U. -/
theorem Source.exterior_three (q : Source M F U B I e d tail wing)
    (pick : ∀ i ∈ I, i ∈ H ∨ tail i ∈ H) : 3 ≤ (H \ U).card := by
  let f (i : α) := if i ∈ H then i else tail i
  have inj : Set.InjOn f I := by
    intro i u j v g
    by_contra n
    obtain ⟨a,b,c⟩ := q.cross u v n
    unfold f at g
    split at g <;> split at g <;> contradiction
  have sub : I.image f ⊆ H \ U := by
    refine image_subset_iff.mpr ?_
    intro i u
    by_cases a : i ∈ H
    · exact mem_sdiff.mpr ⟨by simpa only [f,if_pos a] using a,
        by simpa only [f,if_pos a] using q.index _ u⟩
    rw [show f i = tail i from if_neg a]
    exact mem_sdiff.mpr ⟨(pick _ u).resolve_left a,q.outer _ u⟩
  have := card_le_card sub
  rw [card_image_of_injOn inj,q.three] at this
  exact this

theorem Wheel.force_all (q : Wheel M F U B I e d tail wing step pigment)
    (m : MaximalSize F M) (sz : Uniform 4 F) (h : H.card = 4) (hu : ¬Touch H U)
    (hr : ∀ i ∈ I, ¬Touch H (bar B i (tail i)))
    (hit : ∀ i ∈ I, Touch H (bar B e i) ∨ Touch H (wing i)) : I ⊆ H := by
  have a := q.exterior_three (H := H) (fun i l => (hit _ l).elim
    (fun p => .inl (q.at_contact m sz l h p hu (hr _ l)).2.1)
    (fun p => (q.force l h p (hr _ l)).2))
  have b := card_sdiff_add_card_inter H U
  rw [← q.covers]
  apply image_subset_iff.mpr
  intro i l
  rcases hit _ l with p|p
  · have k := (blocker (sz _ (m.1 q.member)) h (q.join l) hu p).2.2
    omega
  exact (q.force l h p (hr _ l)).1

theorem Source.avoid_index (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Connector M F U W Z)
    (c : ∀ i ∈ I, ¬Touch (bar B e i) Z) :
    Disjoint Z I := by
  obtain ⟨a,s,o⟩ := Sauer.Exchanges.Triples.outside m sz q.member z.member z.outside z.left.2
  refine disjoint_left.mpr ?_
  intro i k u
  have e := (o.mem.mp k).resolve_right (fun v => q.index _ u v.2)
  subst s
  exact c _ u ((q.join u).new_inj o)

theorem Wheel.second (q : Wheel M F U B I e d tail wing step pigment)
    (m : MaximalSize F M) (sz : Uniform 4 F) (o : Offer M F U W Z H) (n : U ≠ W)
    (c : ∀ i ∈ I, ¬Touch (bar B e i) Z)
    (only : ∀ i ∈ I, ∀ T, Private M F (bar B i (tail i)) T → T = wing i) :
    False := by
  have ext (i) (l : i ∈ I) := q.exterior m o c only l
  have sub : I ⊆ H := q.force_all m sz (sz _ o.privateAt.mem)
    (fun g => n (o.privateAt.only _ q.member g.symm))
    (fun i l g => ext _ l (o.privateAt.only _ (q.row l) g.symm).symm)
    (fun i l => (q.offer _ l).blocks o m (c _ l) (q.bridge o.bridge l))
  have small : I ⊆ (H \ W) ∪ (W \ Z) := by
    intro i k
    by_cases l : i ∈ W
    · exact mem_union_right _ (mem_sdiff.mpr ⟨l,fun t =>
        disjoint_left.mp (q.avoid_index m sz o.bridge c) t k⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨sub k,l⟩)
  have := (card_le_card small).trans ((card_union_le _ _).trans
    (Nat.add_le_add o.privateAt.hit.2 o.bridge.flip.left.2.1))
  rw [q.three] at this
  omega

end Sauer.Anchors
