import AnclTaperSource
import AnclScene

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
theorem Taper.flat (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (u : a ∈ J) (g : gap a = a) (v : b ∈ J) :
    gap b = b ∧ peak b = peak a := by
  by_cases k : a = b
  · subst b
    exact ⟨g,rfl⟩
  obtain ⟨t,h,l,r⟩ := third_index q.three u v k
  rcases q.law m sz u v h k r l.symm with ⟨_,x,_,y,_⟩|⟨n,_⟩
  · exact ⟨x,y.symm⟩
  exact (n g).elim

theorem Taper.lat (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (u : a ∈ J) (g : gap a = a) :
    Slope M F (row w) B J (i w) (j w) (j ∘ r) wing (peak a) := by
  have n {v} (h : v ∈ Q) := (q.position _ u).lateral_away q.toSpokes m sz (g.trans (q.index _ u).symm) h
  refine ⟨q.source m sz,n q.root,?_,?_,?_⟩
  · intro l
    exact n (q.here l) (by
      have h := (q.outer (q.here l)).1
      rwa [q.index _ l] at h)
  · intro b v f
    exact n (q.here v) (f.symm ▸ (q.outer (q.here v)).2.1)
  intro b v
  obtain ⟨f,t⟩ := q.flat m sz u g v
  have p := q.position _ v
  have hs := p.lateral_base q.toSpokes (f.trans (q.index _ v).symm)
  have ht := q.fresh_tail (q.here v) p.privateAt
  have h₀ : peak a ∉ B := fun z => n q.root (q.spine q.root z)
  have h₁ : j (r b) ∉ insert (peak a) B := by
    rw [mem_insert,not_or]
    exact ⟨fun z => n (q.here v) (z ▸ (q.outer (q.here v)).2.1),(q.outer (q.here v)).2.2.2.2⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset ht (insert_subset (t ▸ p.owner.fresh) hs))
  rw [sz _ p.privateAt.mem,card_insert_of_notMem h₁,card_insert_of_notMem h₀,q.two]

end Sauer.Anchors
