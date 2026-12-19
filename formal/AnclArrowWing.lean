import AnclArmWing

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
theorem Wing.directed (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (_yz : y ≠ z) (zx : z ≠ x)
    (a : d ≠ i x) (b : e ≠ i y) (l : s = i y) (u : t = i z)
    (cy : face x ∪ face y ∈ X) :
    Directed M F (row x) X d s := by
  have n := (q.disjoint m sz g.here p.here zx).1
  have o := q.outer h.here
  have k : Offer M F (row x) (row y) (face x ∪ face y) H := by
    refine ⟨q.link _ p.here _ h.here xy,h.privateAt,?_⟩
    rw [union_comm]
    exact fun k => h.external q m sz p.here xy.symm (fun f => n (u.symm.trans f)) k.symm
  have j₀ := q.away m sz h.here p.here xy.symm o.2.1 o.2.2.2.2
  have t₀ := q.away m sz g.here p.here zx (q.outer g.here).1 (q.tip _ g.here)
  have st : t ≠ s := fun z => h.owner.new ((z.trans l).symm ▸ o.1)
  have js : s ≠ j y := fun v => o.2.2.1 (l.symm.trans v)
  have jt : j y ≠ t := fun v => h.owner.new (v ▸ o.2.1)
  have t₁ : t ∉ row x := by rwa [u]
  have s₁ : s ∈ H := by rw [l]; exact h.owner.mem.mpr (.inr ⟨b.symm,o.1⟩)
  refine ⟨_,_,_,_,⟨k,mem_union_left _ ((q.at_face p.here).mpr (.inr (p.interior q a))),
    mem_union_right _ ((q.at_face h.here).mpr (.inl l)),l.symm ▸ o.1,p.owner.new,
    t₁,st,⟨e,h.owner⟩,?_⟩,cy⟩
  have sub : ({s,j y,t} : Finset α) ⊆ H \ row x :=
    insert_subset (mem_sdiff.mpr ⟨s₁,p.owner.new⟩) (insert_subset
      (mem_sdiff.mpr ⟨q.fresh_tail h.here h.privateAt,j₀⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨h.owner.fresh,t₁⟩)))
  have v := card_le_card sub
  rw [card_insert_of_notMem (by simp [js,st.symm]),
    card_insert_of_notMem (by simp [jt]),card_singleton] at v
  exact v

theorem Wing.hub (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (cy : face x ∪ face y ∈ X) (cz : face x ∪ face z ∈ X) :
    Hub M F (row x) X d s := by
  refine ⟨⟨P,p.privateAt,p.owner,fun _ l => p.one h g q m sz xy yz zx l⟩,?_⟩
  rcases p.triangle h g q m sz xy yz zx with ⟨a,b,c,l,u⟩|⟨a,b,c,⟨l,u,_⟩|⟨l,_,u⟩⟩
  · exact .inl (p.flexible h g q m sz xy yz zx a b c l u cy cz)
  · exact .inr (p.directed h g q m sz xy yz zx a b l u cy)
  exact .inr (p.directed g h q m sz zx.symm yz.symm xy.symm a c l u cz)

end Sauer.Anchors
