import AnclTaperLateral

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
theorem Taper.arrow (q : Taper M F row face Q w B i j J r wing gap peak) (m : MaximalSize F M) (sz : Uniform 4 F)
    (u : a ∈ J) (g : gap a ≠ a) :
    peak a ∈ J ∧ peak a ≠ a ∧ ∃ c ∈ B, wing a = {c,a,j (r a),peak a} := by
  obtain ⟨b,v,k,f,n,l,t⟩ := q.two_more u
  have ox := (q.position _ u).owner
  have roweq := q.row_at u
  have hx : a ∈ row (r a) := by
    rw [roweq]
    exact mem_bar.mpr (.inr (.inl rfl))
  have g₀ := q.position _ u
  have i₀ := g₀.interior q.toSpokes (fun z => g (z.trans (q.index _ u)))
  have ix : peak a ∈ J := by
    rcases q.law m sz u v f n l t with ⟨d,_⟩|⟨_,_,_,⟨h,_⟩|⟨h,_⟩⟩
    · exact (g d).elim
    · exact h.symm ▸ v
    exact h.symm ▸ f
  have dl : peak a ≠ a := fun e => ox.new (e.symm ▸ hx)
  obtain ⟨c,h⟩ := card_pos.mp (show 0 < (B.erase (gap a)).card by
    rw [card_erase_of_mem i₀,q.two];decide)
  obtain ⟨l₀,b₀⟩ := mem_erase.mp h
  have cu := q.spine (q.here u) b₀
  have ju := (q.outer (q.here u)).2.1
  have an : a ∉ B := by
    have g' := q.toSpokes.tip _ (q.here u)
    rwa [q.index _ u] at g'
  have kt := q.tail _ (q.here u)
  rw [q.index _ u,mem_insert,not_or] at kt
  refine ⟨ix,dl,c,b₀,four_eq (sz _ g₀.privateAt.mem)
    (ox.mem.mpr (.inr ⟨l₀,cu⟩)) (ox.mem.mpr (.inr ⟨g.symm,hx⟩))
    (q.fresh_tail (q.here u) g₀.privateAt) ox.fresh ?_ ?_ ?_ (Ne.symm kt.1) dl.symm ?_⟩
  · exact fun z => an (z ▸ b₀)
  · exact fun z => kt.2 (z ▸ b₀)
  · exact fun z => ox.new (z ▸ cu)
  exact fun z => ox.new (z ▸ ju)

end Sauer.Anchors
