import AnclTrace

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

/-- If the bridge is clean then the far root must meet the base.
Otherwise every point of U outside the base belongs to W, so the
external point of R ∩ H also lies in W ∩ R and hence in Y, impossible. -/
theorem Fork.root_base (p : Fork M F U N C D W R Z Y H)
    (h : Anchor M F U N C D d t u v) (m : MaximalSize F M) (sz : Uniform 4 F) :
    ∃ a ∈ U ∩ N, a ∈ W := by
  by_cases z : Hinders N v Z
  · exact (h.roots m sz p.link p.hn p.hu z).2
  by_contra! no
  have two := (common_two m sz p.link p.hu).1
  have sub : U ∩ W ⊆ U \ N := by
    intro x g
    obtain ⟨i,j⟩ := mem_inter.mp g
    exact mem_sdiff.mpr ⟨i,fun k => no _ (mem_inter.mpr ⟨i,k⟩) j⟩
  have q := (h.enter m sz).2.2
  have n := card_sdiff_add_card_inter U N
  have n4 := sz _ (m.1 h.first.left.1)
  have eq := eq_of_subset_of_card_le sub (by omega)
  have cover : R ∩ H ⊆ R ∩ insert v N := by
    intro x l
    obtain ⟨i,j⟩ := mem_inter.mp l
    by_cases k : x ∈ insert v N
    · exact mem_inter.mpr ⟨i,k⟩
    have xu := p.trace h m sz z (mem_sdiff.mpr ⟨j,k⟩)
    have xw : x ∈ U ∩ W := eq.symm ▸ (mem_sdiff.mpr
      ⟨xu,fun f => k (mem_insert_of_mem f)⟩ : x ∈ U \ N)
    have xy := (common_two m sz p.offer.bridge p.rw.symm).2
      (mem_inter.mpr ⟨(mem_inter.mp xw).2,i⟩)
    exact (p.shared h m sz z).1.symm ▸ (mem_inter.mpr ⟨xy,j⟩ : x ∈ Y ∩ H)
  have k := p.offer.bridge.flip.left.1
  have a := near_bound (sz _ (m.1 k)) p.offer.privateAt.hit
  have b := (card_le_card cover).trans (h.limit m sz k p.rn)
  omega

/-- Auxiliary bound of Sections 13 and 14. The three-set is written
as the part of the five-set outside U. Only an upper bound at W is
needed for the application. -/
theorem Fork.bounds (p : Fork M F U N C D W R Z Y H)
    (h : Anchor M F U N C D d t u v) (m : MaximalSize F M) (sz : Uniform 4 F) :
    (insert v N \ U).card = 3 ∧ (W ∩ (insert v N \ U)).card ≤ 1 ∧
      (R ∩ (insert v N \ U)).card = 2 ∧ v ∈ H ∧
      (Hinders N v Z → v ∈ W) ∧ (¬Hinders N v Z → v ∈ R) := by
  have h4 := sz _ p.offer.privateAt.mem
  have n4 := sz _ (m.1 h.first.flip.left.1)
  have f := p.block h m sz
  have vn := h.far m sz
  have a := f.retain h m sz h4 (p.away h).2.2.1
    p.offer.bridge.flip.left.1 p.rn p.offer.privateAt.hit
  have eq : insert v N ∩ U = N ∩ U := by
    ext x; simp only [mem_inter,mem_insert];grind
  have size := card_sdiff_add_card_inter (insert v N) U
  rw [eq,inter_comm N U,(h.enter m sz).2.2,card_insert_of_notMem h.crown.out,n4] at size
  refine ⟨by omega,?_,?_,(f.major n4 h4 h.crown.out (p.away h).2.2.1).1,
    fun z => (h.roots m sz p.link p.hn p.hu z).1,fun z => (p.shared h m sz z).2⟩
  · obtain ⟨b,i,j⟩ := p.root_base h m sz
    have sub : W ∩ (insert v N \ U) ⊂ W ∩ insert v N :=
      ⟨inter_subset_inter Subset.rfl sdiff_subset,fun k =>
        (mem_sdiff.mp (mem_inter.mp (k (mem_inter.mpr
          ⟨j,mem_insert_of_mem (mem_inter.mp i).2⟩))).2).2 (mem_inter.mp i).1⟩
    have := (card_lt_card sub).trans_le (h.limit m sz p.link.flip.left.1 p.hn)
    omega
  · have eq' : R ∩ (insert v N \ U) = R ∩ insert v N := by
      refine Subset.antisymm (inter_subset_inter Subset.rfl sdiff_subset) ?_
      intro x i
      obtain ⟨j,k⟩ := mem_inter.mp i
      refine mem_inter.mpr ⟨j,mem_sdiff.mpr ⟨k,?_⟩⟩
      intro xu
      have xn := (mem_insert.mp k).resolve_left (fun e => vn (e ▸ xu))
      exact disjoint_left.mp (p.off_base h m sz) (mem_inter.mpr ⟨xu,xn⟩) j
    rw [eq',a.1]

end Sauer.Anchors
