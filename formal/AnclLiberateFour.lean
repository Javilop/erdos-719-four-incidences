import AnclLiberateThree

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
open Sauer.Products
variable {S : Finset α}
theorem Wing.release_one (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (a : d = i x) (b : e = i y) (c : f = i z) (l : s = t) (u : t = r)
    (present : Present Q face X) :
    Released M F (row x) (insert s B) X :=
  ⟨d,s,p.flexible h g q m sz xy yz zx a b c l u
    (present _ p.here _ h.here xy) (present _ p.here _ g.here zx.symm),
    P,p.privateAt,p.owner,fun _ v => p.one h g q m sz xy yz zx v,
    insert_subset p.owner.fresh (p.lateral_base q a)⟩

theorem Wing.release_four (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    {k l : α} (o : Wing M F row Q w T k l) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z)
    (present : Present Q face X) :
    Released M F (row x) (insert s B) X ∧ Released M F (row y) (insert s B) X ∧
    Released M F (row z) (insert s B) X ∧ Released M F (row w) (insert s B) X := by
  obtain ⟨a,b,c,k₀,d₀,e₀,f₀⟩ := p.four h g q m sz xy yz zx o wx wy wz
  refine ⟨p.release_one h g q m sz xy yz zx a b c d₀ e₀ present,?_,?_,?_⟩
  · rw [d₀]
    exact h.release_one g p q m sz yz zx xy b c a e₀ (d₀.trans e₀).symm present
  · rw [d₀,e₀]
    exact g.release_one p h q m sz zx xy yz c a b (d₀.trans e₀).symm d₀ present
  rw [d₀,e₀,f₀]
  exact o.release_one p h q m sz wx xy wy.symm k₀ a b ((d₀.trans e₀).trans f₀).symm d₀ present

theorem four_points (q : Q.card = 4) :
    ∃ x ∈ Q, ∃ y ∈ Q, ∃ z ∈ Q, ∃ w ∈ Q,
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ ∀ t ∈ Q, t = x ∨ t = y ∨ t = z ∨ t = w := by
  classical
  obtain ⟨x,u,y,v,n⟩ := one_lt_card.mp (show 1 < Q.card by rw [q];decide)
  obtain ⟨z,o,w,p,k⟩ := one_lt_card.mp (show 1 < ((Q.erase x).erase y).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,v⟩),card_erase_of_mem u,q];decide)
  obtain ⟨a,b⟩ := mem_erase.mp o
  obtain ⟨c,d⟩ := mem_erase.mp p
  obtain ⟨e,f⟩ := mem_erase.mp b
  obtain ⟨g,h⟩ := mem_erase.mp d
  have eq := four_eq q u v f h n e.symm g.symm a.symm c.symm k
  refine ⟨x,u,y,v,z,f,w,h,n,a.symm,e,g,c,k.symm,?_⟩
  intro t i
  rwa [eq,mem_insert,mem_insert,mem_insert,mem_singleton] at i

theorem Direct.four (p : Direct M F row face Q) (m : MaximalSize F M) (sz : Uniform 4 F)
    (c : Present Q face X) (h : (spotted M F row Q).card = 4) :
    ∃ S, S.Nonempty ∧ Releasable M F row Q S X := by
  obtain ⟨x,u,y,v,z,k,w,a,n,o,l,wx,wy,wz,t⟩ := four_points h
  obtain ⟨_,_,s,i⟩ := p.with_wing m sz u
  obtain ⟨_,_,_,j⟩ := p.with_wing m sz v
  obtain ⟨_,_,_,g⟩ := p.with_wing m sz k
  obtain ⟨_,_,_,r⟩ := p.with_wing m sz a
  obtain ⟨B,_,_,q⟩ := p.spokes m sz
  have f : s ∉ B := fun z => i.owner.new (q.spine i.here z)
  obtain ⟨d,e,y₀,z₀⟩ := i.release_four j g q m sz n o l r wx wy wz c
  refine ⟨insert s B,insert_nonempty _ _,fun _ => ⟨by rw [card_insert_of_notMem f,q.two],?_⟩⟩
  intro b h
  rcases t b h with rfl|rfl|rfl|rfl
  · exact d
  · exact e
  · exact y₀
  exact z₀

end Sauer.Anchors
