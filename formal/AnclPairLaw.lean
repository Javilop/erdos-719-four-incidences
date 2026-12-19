import AnclWing

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

theorem Wing.must_hit (p : Wing M F row Q x P d s) (r : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j) (m : MaximalSize F M) (sz : Uniform 4 F)
    (n : x ≠ y) (a : s ≠ i y) (b : t ≠ i x) : Touch P H := by
  apply (q.link _ p.here _ r.here n).law m p.privateAt r.privateAt
    (p.external q m sz r.here n a)
  rw [union_comm]
  exact r.external q m sz p.here n.symm b

/-- An interior replacement retains both outer points. To meet it
without aiming at its index the other replacement must aim at the tail. -/
theorem Wing.tail_forced (p : Wing M F row Q x P d s) (r : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j) (m : MaximalSize F M) (sz : Uniform 4 F)
    (n : x ≠ y) (a : s ≠ i y) (b : t ≠ i x) (h : d ≠ i x) : t = j x := by
  have hit := p.must_hit r q m sz n a b
  obtain ⟨i₀,j₀,dif,iu,ju⟩ := q.outer p.here
  have ii := q.away m sz p.here r.here n i₀ iu
  have jj := q.away m sz p.here r.here n j₀ ju
  have u : i x ∈ P := p.owner.mem.mpr (.inr ⟨h.symm,i₀⟩)
  have v : i x ∉ H := fun k => (r.owner.mem.mp k).elim b.symm (fun z => ii z.2)
  have g := hit.keep u v (q.fresh_tail p.here p.privateAt) dif.symm
  exact ((r.owner.mem.mp g).resolve_right (fun k => jj k.2)).symm

def PairLaw (ix jx iy jy d s e t : α) : Prop :=
  (d = ix ∧ e = iy ∧ s = t) ∨ (d ≠ ix ∧ s = iy) ∨ (e ≠ iy ∧ t = ix) ∨
    (d ≠ ix ∧ e ≠ iy ∧ t = jx ∧ s = jy)

theorem Wing.law (p : Wing M F row Q x P d s) (r : Wing M F row Q y H e t)
    (q : Spokes M F row face Q B i j) (m : MaximalSize F M) (sz : Uniform 4 F)
    (n : x ≠ y) : PairLaw (i x) (j x) (i y) (j y) d s e t := by
  have s₀ (l : d = i x) := p.lateral_away q m sz l r.here
  have t₀ (l : e = i y) := r.lateral_away q m sz l p.here
  obtain ⟨ix,jx,_⟩ := q.outer p.here
  obtain ⟨iy,jy,_,_,jy'⟩ := q.outer r.here
  by_cases a : s = i y
  · exact .inr (.inl ⟨fun l => s₀ l (a.symm ▸ iy),a⟩)
  by_cases b : t = i x
  · exact .inr (.inr (.inl ⟨fun l => t₀ l (b.symm ▸ ix),b⟩))
  by_cases h : d = i x
  · have g : e = i y := by
      by_contra v
      exact s₀ h ((r.tail_forced p q m sz n.symm b a v).symm ▸ jy)
    have meet := r.must_hit p q m sz n.symm b a
    have jj := q.away m sz r.here p.here n.symm (q.outer r.here).2.1 jy'
    have v : j y ∉ P := fun u => (p.owner.mem.mp u).elim
      (fun z => s₀ h (z ▸ jy)) (fun k => jj k.2)
    have e₀ : t ≠ j y := fun l => r.owner.new (l.symm ▸ jy)
    have k := meet.keep (q.fresh_tail r.here r.privateAt) v r.owner.fresh e₀
    exact .inl ⟨h,g,((p.owner.mem.mp k).resolve_right (fun w => t₀ g w.2)).symm⟩
  have a₀ := p.tail_forced r q m sz n a b h
  have g : e ≠ i y := fun l => t₀ l (a₀.symm ▸ jx)
  exact .inr (.inr (.inr ⟨h,g,a₀,r.tail_forced p q m sz n.symm b a g⟩))

end Sauer.Anchors
