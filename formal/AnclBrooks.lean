import AnclFrontier

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- Brooks's theorem for finite subcubic graphs. -/
theorem brooks (h : Subcubic V Adj) (free : ∀ Q, ¬Clique V Adj Q) :
    Colourable V Adj := by
  classical
  by_contra n
  let L := V.powerset.filter fun X => ¬ Colourable X Adj
  obtain ⟨W,j,m⟩ := exists_min_image L Finset.card (show L.Nonempty from
    ⟨V,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n⟩⟩)
  obtain ⟨u,t⟩ := mem_filter.mp j
  have i := mem_powerset.mp u
  have c : Critical W Adj := by
    refine ⟨h.sub i,t,?_⟩
    intro X k
    by_contra f
    exact (card_lt_card k).not_ge (m X (mem_filter.mpr ⟨mem_powerset.mpr (k.1.trans i),f⟩))
  obtain ⟨z,k,a,r,b,e,p,q,d,g⟩ := c.wedge (fun Q u => free Q (u.sub i))
  let T := W.powerset.filter fun X => Last W Adj a b X
  have l := Last.start c.graph k r e p q d
  obtain ⟨B,mB,maxB⟩ := exists_max_image T Finset.card
    (show T.Nonempty from ⟨{z},mem_filter.mpr
      ⟨mem_powerset.mpr l.inside,l⟩⟩)
  have u := (mem_filter.mp mB).2
  have step (X) (y : Last W Adj a b X) : X.card ≤ B.card :=
    maxB X (mem_filter.mpr ⟨mem_powerset.mpr y.inside,y⟩)
  have size := step _ l
  rw [card_singleton] at size
  exact u.finish c (card_pos.mp size) r e d g step

/-- Remove all complete components before using three colours. -/
theorem outside (h : Subcubic V Adj) : Colourable (Ordinary V Adj) Adj := by
  have b : Ordinary V Adj ⊆ V := fun _ i => (mem_ordinary.mp i).1
  apply brooks (h.sub b)
  intro Q q
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < Q.card by rw [q.2.1];decide)
  exact (mem_ordinary.mp (q.1 i)).2 Q (q.sub b) i

end Sauer.Anchors
