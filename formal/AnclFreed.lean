import AnclTriangle
import AnclNear

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α}

/-- In a three-marked ordinary component the private exchange at a
marked position avoids the connector to the fourth position. -/
theorem Wing.release (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (l : w ∈ Q) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :
    Offer M F (row w) (row x) (face w ∪ face x) P := by
  have n : s ≠ i w := by
    rcases p.triangle h g q m sz xy yz zx with ⟨a,_⟩|⟨_,_,_,b⟩
    · exact fun k => p.lateral_away q m sz a l (k.symm ▸ (q.outer l).1)
    rcases b with ⟨a,_⟩|⟨a,_⟩
    · exact fun k => (q.disjoint m sz l h.here wy).1 (k.symm.trans a)
    exact fun k => (q.disjoint m sz l g.here wz).1 (k.symm.trans a)
  refine ⟨q.link _ l _ p.here wx,p.privateAt,?_⟩
  rw [union_comm]
  exact fun k => p.external q m sz l wx.symm n k.symm

theorem Spokes.separated (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : x ∈ Q)
    (v : y ∈ Q) (n : x ≠ y) : row x ∩ row y = B := by
  symm
  exact eq_of_subset_of_card_le (subset_inter (q.spine u) (q.spine v))
    ((ground_far m sz (q.member _ u) (q.member _ v) (fun k => n (q.distinct u v k))).trans
      q.two.ge)

theorem Spokes.supports [DecidableEq β] (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (l : w ∈ Q) :
    ((Q.erase w).image row).card = 3 ∧
      ∀ R ∈ (Q.erase w).image row, ∀ T ∈ (Q.erase w).image row, R ≠ T →
          R ∩ T ⊆ row w := by
  constructor
  · have inj : Set.InjOn row (Q.erase w) :=
      fun _ i _ j => q.distinct (mem_of_mem_erase i) (mem_of_mem_erase j)
    rw [card_image_of_injOn inj,card_erase_of_mem l,q.size]
  intro R r T t n
  obtain ⟨x,g,rfl⟩ := mem_image.mp r
  obtain ⟨y,h,rfl⟩ := mem_image.mp t
  rw [q.separated m sz (mem_of_mem_erase g) (mem_of_mem_erase h)
    (fun z => n (congrArg row z))]
  exact q.spine l

end Sauer.Anchors
