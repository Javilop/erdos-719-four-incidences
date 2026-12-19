import AnclHub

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
theorem Wing.flat_form (p : Wing M F row Q x P d s)
    (q : Spokes M F row face Q B i j) (_m : MaximalSize F M) (sz : Uniform 4 F)
    (a : d = i x) : P = bar B s (j x) := by
  have t := q.fresh_tail p.here p.privateAt
  have l := p.lateral_base q a
  have o := q.outer p.here
  have n : s ∉ B := fun z => p.owner.new (q.spine p.here z)
  have f : j x ∉ insert s B := by
    rw [mem_insert,not_or]
    exact ⟨fun z => p.owner.new (z ▸ o.2.1),o.2.2.2.2⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset t (insert_subset p.owner.fresh l))
  rw [sz _ p.privateAt.mem,card_insert_of_notMem f,card_insert_of_notMem n,q.two]

theorem Spokes.join_bar (q : Spokes M F row face Q B i j) (a : x ∈ Q) (b : y ∈ Q) :
    face x ∪ face y = bar B (i x) (i y) := by
  ext l
  simp only [mem_union,q.named _ a,q.named _ b,mem_insert,mem_bar]
  grind

theorem Wing.arm (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j) (m : MaximalSize F M) (sz : Uniform 4 F)
    (xy : x ≠ y) (a : d = i x) (b : e = i y) (c : s = t) :
    Arm M F (row x) B d s (i y) (j y) := by
  have o := q.outer h.here
  have n := p.lateral_away q m sz a h.here
  have r : t ≠ i x := fun z => h.lateral_away q m sz b p.here (z.symm ▸ (q.outer p.here).1)
  have k : Offer M F (row x) (row y) (face x ∪ face y) H := by
    refine ⟨q.link _ p.here _ h.here xy,h.privateAt,?_⟩
    rw [union_comm]
    exact fun g => h.external q m sz p.here xy.symm r g.symm
  have eq : row y = bar B (i y) (j y) := by rw [q.owner _ h.here,q.named _ h.here,bar]
  rw [eq,q.join_bar p.here h.here,h.flat_form q m sz b,← a,← c] at k
  exact ⟨q.two,q.spine p.here,p.owner.hole,a.symm ▸ q.tip _ p.here,p.owner.new,
    q.away m sz h.here p.here xy.symm o.1 o.2.2.2.1,
    q.away m sz h.here p.here xy.symm o.2.1 o.2.2.2.2,
    fun z => n (z.symm ▸ o.1),fun z => n (z.symm ▸ o.2.1),k⟩

theorem Wing.flexible (p : Wing M F row Q x P d s) (h : Wing M F row Q y H e t)
    (g : Wing M F row Q z G f r) (q : Spokes M F row face Q B i j)
    (m : MaximalSize F M) (sz : Uniform 4 F) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (a : d = i x) (b : e = i y) (c : f = i z) (l : s = t) (u : t = r)
    (cy : face x ∪ face y ∈ X) (cz : face x ∪ face z ∈ X) :
    FreeArms M F (row x) X d s := by
  rw [q.join_bar p.here h.here,← a] at cy
  rw [q.join_bar p.here g.here,← a] at cz
  intro v
  by_cases n : j y = v
  · have k := (q.disjoint m sz h.here g.here yz).2.2.2
    exact ⟨_,_,_,p.arm g q m sz zx.symm a c (l.trans u),cz,fun f => k (n.trans f.symm)⟩
  exact ⟨_,_,_,p.arm h q m sz xy a b l,cy,n⟩

end Sauer.Anchors
