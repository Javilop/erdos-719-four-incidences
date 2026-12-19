import AnclNear

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}

/-- Section 12. The two contacts replace the same unmarked point
of U by distinct points of a four-marked row N. -/
structure Anchor (M F : Family α) (U N C D : Finset α) (d t u v : α) : Prop where
  diff : U ≠ N
  first : Connector M F U N C
  second : Connector M F U N D
  atC : Owner U C d t
  atD : Owner U D d u
  two : t ≠ u
  unmarked : d ∉ marks M F U
  full : ∀ a ∈ N, a ∈ marks M F N
  crown : Top M F N v

theorem Connector.by_face (m : MaximalSize F M) (sz : Uniform 4 F)
    (h : Connector M F U N C) (_i : d ∈ U) (s : U.erase d ⊆ C) :
    ∃ t, Owner U C d t := by
  obtain ⟨a,t,o⟩ := Sauer.Exchanges.Triples.outside m sz h.left.1 h.member h.outside h.left.2
  have e : a = d := Classical.byContradiction fun n =>
    o.not_hole (s (mem_erase.mpr ⟨n,o.hole⟩))
  exact ⟨t,e ▸ o⟩

theorem Auxiliary.anchor (h : Auxiliary M F row face Q x N C D)
    (m : MaximalSize F M) (sz : Uniform 4 F) :
    ∃ d t u v, Anchor M F (row x) N C D d t u v := by
  have ne : row x ≠ N := by
    intro f
    have := h.short _ h.here
    rw [f,h.four] at this
    omega
  have full : N = marks M F N := by
    symm
    exact eq_of_subset_of_card_le (fun _ i => mark_sub i)
      (by rw [h.four,sz _ (m.1 h.recipient)])
  obtain ⟨v,p⟩ := top_exists m sz h.recipient (by rw [h.four];decide)
  obtain ⟨d,k,n,e⟩ := h.fresh _ h.here
  obtain ⟨t,l⟩ := h.first.by_face m sz k (e ▸ h.atFirst)
  obtain ⟨u,r⟩ := h.second.by_face m sz k (e ▸ h.atSecond)
  refine ⟨d,t,u,v,ne,h.first,h.second,l,r,?_,n,fun _ i => ?_,p⟩
  · intro j
    exact h.different (by rw [l.eq,r.eq,j])
  exact full ▸ i

theorem Anchor.flip (h : Anchor M F U N C D d t u v) : Anchor M F U N D C d u t v :=
  ⟨h.diff,h.second,h.first,h.atD,h.atC,h.two.symm,h.unmarked,h.full,h.crown⟩

theorem Anchor.enter (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) : t ∈ N ∧ d ∉ N ∧ (U ∩ N).card = 2 := by
  have j := h.first.left.1
  have k := h.first.flip.left.1
  obtain ⟨a,b,_⟩ := blocker (sz _ (m.1 j)) (sz _ (m.1 k)) h.atC
    (fun p => h.diff (m.2.1 _ j _ k p.symm)) h.first.flip.left.2
  exact ⟨a,b,(common_two m sz h.first h.diff).1⟩

end Sauer.Anchors
