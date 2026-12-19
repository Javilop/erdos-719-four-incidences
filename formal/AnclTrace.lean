import AnclFailure

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
open Sauer.Products

theorem Anchor.rest (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) : N \ U = {t,u} := by
  have n4 := sz _ (m.1 h.first.flip.left.1)
  have size := card_sdiff_add_card_inter N U
  rw [inter_comm, (h.enter m sz).2.2] at size
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_sdiff.mpr ⟨(h.enter m sz).1,h.atC.new⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(h.flip.enter m sz).1,h.atD.new⟩))
  rw [card_insert_of_notMem (by simp [h.two]),card_singleton]
  omega

theorem Fork.shared (p : Fork M F U N C D W R Z Y H) (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) (e : ¬Hinders N v Z) :
    R ∩ insert v N = Y ∩ H ∧ v ∈ R := by
  obtain ⟨f,g⟩ := p.clean h m sz e
  have r := p.offer.bridge.flip.left.1
  have n4 := sz _ (m.1 h.first.flip.left.1)
  have y4 := sz _ p.offer.bridge.member
  have h4 := sz _ p.offer.privateAt.mem
  obtain ⟨size,i⟩ := f.retain h m sz y4 (p.away h).2.1 r p.rn p.offer.bridge.flip.left.2
  have j := (g.retain h m sz h4 (p.away h).2.2.1 r p.rn p.offer.privateAt.hit).2
  have eq := eq_of_subset_of_card_le (subset_inter i j)
    ((far_bound y4 h4 p.offer.clear).trans size.ge)
  have vy := (f.major n4 y4 h.crown.out (p.away h).2.1).1
  have vh := (g.major n4 h4 h.crown.out (p.away h).2.2.1).1
  exact ⟨eq,(mem_inter.mp (eq.symm ▸ (mem_inter.mpr ⟨vy,vh⟩ : v ∈ Y ∩ H))).1⟩

theorem Anchor.option_at (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (a₀ : a ∈ C ∩ N) :
    Offer M F U N C (insert v (N.erase a)) := by
  obtain ⟨b,w,o,g⟩ := h.atTarget m sz
  have e : b ≠ a := fun k => o.not_hole (k.symm ▸ (mem_inter.mp a₀).1)
  have j := h.full a (mem_inter.mp a₀).2
  exact ⟨h.first,h.crown.atMark a j,apart o ⟨mark_sub j,h.crown.out,rfl⟩ e g⟩

/-- Under a clean bridge the external point of H has to lie in U.
Indeed an omission indexed by the second common point works unless
the corresponding connector touches H. -/
theorem Fork.trace (p : Fork M F U N C D W R Z Y H) (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) (e : ¬Hinders N v Z) : H \ insert v N ⊆ U := by
  obtain ⟨_,g⟩ := p.clean h m sz e
  have r := p.offer.bridge.flip.left.1
  have n4 := sz _ (m.1 h.first.flip.left.1)
  have h4 := sz _ p.offer.privateAt.mem
  have s := g.retain h m sz h4 (p.away h).2.2.1 r p.rn p.offer.privateAt.hit
  obtain ⟨a,i,j⟩ : ∃ a ∈ R, a ∈ N := by
    by_contra! deny
    have sub : R ∩ insert v N ⊆ {v} := by
      intro b l
      obtain ⟨f,k⟩ := mem_inter.mp l
      exact mem_singleton.mpr ((mem_insert.mp k).resolve_right (deny b f))
    have := card_le_card sub
    rw [s.1,card_singleton] at this
    omega
  have b : a ∈ N \ U := mem_sdiff.mpr ⟨j,fun k =>
    disjoint_left.mp (p.off_base h m sz) (mem_inter.mpr ⟨k,j⟩) i⟩
  rw [h.rest m sz,mem_insert,mem_singleton] at b
  have step {C D : Finset α} {t u : α} (z : Fork M F U N C D W R Z Y H)
      (o : Anchor M F U N C D d t u v) (l : a = t) : H \ insert v N ⊆ U := by
    have k : a ∈ C ∩ N := mem_inter.mpr ⟨l.symm ▸ o.atC.fresh,j⟩
    have f : a ∈ R ∩ N := mem_inter.mpr ⟨i,j⟩
    have hit : Touch C H := Classical.byContradiction fun c =>
      z.stop m (o.option_at m sz k) c (fun t' => e ⟨_,j,t'⟩)
        (h.protect m sz (sz _ p.offer.bridge.member) (p.away h).2.1 r p.rn
          p.offer.bridge.flip.left.2 f)
        (h.protect m sz h4 (p.away h).2.2.1 r p.rn p.offer.privateAt.hit f)
    have vh := (g.major n4 h4 h.crown.out (p.away h).2.2.1).1
    have vn : v ∉ C := fun k' => (o.atC.mem.mp k').elim
      (fun z' => h.crown.out (z'.symm ▸ (o.enter m sz).1))
      (fun k'' => h.far m sz k''.2)
    intro x g'
    obtain ⟨x₀,x₁⟩ := mem_sdiff.mp g'
    obtain ⟨x₂,x₃⟩ := not_or.mp (mt mem_insert.mpr x₁)
    exact ((o.atC.mem.mp (hit.symm.keep vh vn x₀ x₂)).resolve_left
      (fun z' => x₃ (z'.symm ▸ (o.enter m sz).1))).2
  exact b.elim (step p h) (step p.flip h.flip)

end Sauer.Anchors
