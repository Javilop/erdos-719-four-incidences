import AnclDuel
import AnclFan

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

variable {B' I' : Finset α} {e' d' x' : α} {tail' step' pigment' : α → α}
variable {wing' : α → Finset α}
theorem Source.index_inj (q : Source M F U B I e d tail wing) :
    Set.InjOn (fun i => bar B i (tail i)) I := by
  intro i u j v g
  change bar B i (tail i) = bar B j (tail j) at g
  have t : i ∈ bar B j (tail j) := by rw [← g];exact mem_bar.mpr (.inr (.inl rfl))
  exact ((mem_bar.mp t).resolve_left (fun f => q.side _ v (f ▸ u))).resolve_right (q.foreign u).1

theorem Source.separation (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I) (n : i ≠ j) :
    bar B i (tail i) ∩ bar B j (tail j) = B := by
  symm
  have r : bar B i (tail i) ≠ bar B j (tail j) := fun z => n (q.index_inj u v z)
  refine eq_of_subset_of_card_le ?_ ((ground_far m sz (q.row u) (q.row v) r).trans q.two.ge)
  intro x l
  exact mem_inter.mpr ⟨mem_bar.mpr (.inr (.inr l)),mem_bar.mpr (.inr (.inr l))⟩

theorem Source.limit (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (k : L.card = 3) (t : (U ∩ L).card ≤ 1)
    (r : ∀ i ∈ I, 2 ≤ (bar B i (tail i) ∩ L).card) : False := by
  refine fan_count (I.image fun i => bar B i (tail i)) U L
    (by rw [card_image_of_injOn q.index_inj,q.three]) k t ?_ ?_
  · intro R w
    obtain ⟨i,u,rfl⟩ := mem_image.mp w
    exact r _ u
  intro R w T h n
  obtain ⟨i,u,rfl⟩ := mem_image.mp w
  obtain ⟨j,v,rfl⟩ := mem_image.mp h
  rw [q.separation m sz u v (fun z => n (by rw [z]))]
  exact q.core

theorem Source.one_index (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Connector M F U W Z)
    (c : ∀ i ∈ I, ¬Touch (bar B e i) Z) :
    (W ∩ I).card ≤ 1 := by
  have sub : W ∩ I ⊆ W \ Z := by
    intro x h
    obtain ⟨l,r⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨l,fun k => disjoint_left.mp (q.avoid_index m sz z c) k r⟩
  exact (card_le_card sub).trans z.flip.left.2.1

theorem Slope.triple (q : Slope M F U B I e d tail wing x) :
    (insert x B).card = 3 := by rw [card_insert_of_notMem q.off,q.two]

theorem Slope.omit_base (q : Slope M F U B I e d tail wing x)
    (m : MaximalSize F M) (sz : Uniform 4 F) (k : W ∈ M)
    (r : ∀ i ∈ I, W ≠ bar B i (tail i)) :
    ¬insert x B ⊆ W := by
  obtain ⟨i,u⟩ := card_pos.mp (show 0 < I.card by rw [q.three]; decide)
  have f : insert x B ⊆ wing i := by
    rw [q.formula _ u,bar]
    exact subset_insert _ _
  intro t
  exact r _ u ((q.offer _ u).privateAt.only _ k (touching_face
    (by rw [sz _ (m.1 k),sz _ (q.offer _ u).privateAt.mem])
    (by rw [q.triple,sz _ (m.1 k)]) t f))

theorem Source.single_bridge (q : Source M F U B I e d tail wing)
    (t : ¬A ⊆ U) (v : A ⊆ bar B e i) (w : A ⊆ bar B e j) : i = j := by
  by_contra n
  apply t
  intro a k
  have r := mem_bar.mp (v k)
  have s := mem_bar.mp (w k)
  rw [q.root,mem_bar]
  grind

end Sauer.Anchors
