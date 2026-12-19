import AnclTaperIndex

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {J : Finset α} {k l z' : α} {r : α → β} {wing : α → Finset α} {gap peak : α → α}
theorem Taper.source (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F) :
    Source M F (row w) B J (i w) (j w) (j ∘ r) wing := by
  refine ⟨q.two,q.three,?_,q.tip _ q.root,q.tail _ q.root,?_,?_,
    fun _ h => q.left_out m sz h,?_,fun _ h => q.release m sz h,?_⟩
  · rw [q.owner _ q.root,q.named _ q.root,bar]
  · intro a h
    have t := q.outer (q.here h)
    have l := q.away m sz (q.here h) q.root (q.different _ h) t.1 t.2.2.2.1
    rwa [q.index _ h] at l
  · intro a h
    have t := q.outer (q.here h)
    exact q.away m sz (q.here h) q.root (q.different _ h) t.2.1 t.2.2.2.2
  · intro a h b f g
    by_contra n
    exact (q.disjoint m sz (q.here h) (q.here f) (q.dist h f n)).2.2.2 g
  intro a h b f n
  have t := q.join (q.here f) (q.here h) (q.dist h f n).symm
  rw [q.row_at h,q.row_at f,q.index _ h,q.index _ f] at t
  exact t.flip

theorem Taper.law (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : a ∈ J) (u : b ∈ J) (v : k ∈ J) (n : a ≠ b) (t : b ≠ k) (s : k ≠ a) :
    Triangle a b k (gap a) (peak a) (gap b) (peak b) (gap k) (peak k) := by
  have g := (q.position _ h).triangle (q.position _ u) (q.position _ v)
    q.toSpokes m sz (q.dist h u n) (q.dist u v t) (q.dist v h s)
  rwa [q.index _ h,q.index _ u,q.index _ v] at g

end Sauer.Anchors
