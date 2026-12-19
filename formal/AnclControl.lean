import AnclReserve

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}

/-- A blocker meets a private option at N. -/
def Hinders (N : Finset α) (v : α) (Z : Finset α) :=
  ∃ a ∈ N, Touch Z (insert v (N.erase a))

theorem Hinders.major (g : Hinders N v Z) (n4 : N.card = 4) (z4 : Z.card = 4)
    (out : v ∉ N) (f : ¬Touch Z N) :
    v ∈ Z ∧ (Z ∩ N).card = 2 ∧ (Z ∩ insert v N).card = 3 := by
  obtain ⟨a,k,l⟩ := g
  obtain ⟨i,_,size⟩ := blocker n4 z4 ⟨k,out,rfl⟩ f l
  have eq : Z ∩ insert v N = insert v (Z ∩ N) := by
    ext x; simp only [mem_inter,mem_insert];grind
  exact ⟨i,size,by rw [eq,card_insert_of_notMem
    (show v ∉ Z ∩ N from fun j => out (mem_inter.mp j).2),size]⟩

theorem Hinders.retain (g : Hinders N v Z) (h : Anchor M F U N C D d t u v)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z4 : Z.card = 4)
    (f : ¬Touch Z N) (i : W ∈ M) (n : W ≠ N) (l : Touch W Z) :
    (W ∩ insert v N).card = 2 ∧ W ∩ insert v N ⊆ Z := by
  have size := (g.major (sz _ (m.1 h.first.flip.left.1)) z4 h.crown.out f).2.2
  have bound := h.limit m sz i n
  let X := Z ∩ insert v N
  have sub : X \ W ⊆ Z \ W := by
    intro x j
    obtain ⟨k,a⟩ := mem_sdiff.mp j
    exact mem_sdiff.mpr ⟨(mem_inter.mp k).1,a⟩
  have q := (card_le_card sub).trans l.2
  have b : X ∩ W ⊆ W ∩ insert v N :=
    subset_inter inter_subset_right (inter_subset_left.trans inter_subset_right)
  have s := card_le_card b
  have p := card_sdiff_add_card_inter X W
  change X.card = 3 at size
  have e := eq_of_subset_of_card_le b (by omega)
  exact ⟨by omega,e ▸ (inter_subset_left.trans inter_subset_left)⟩

theorem Anchor.roots (h : Anchor M F U N C D d t u v) (m : MaximalSize F M)
    (sz : Uniform 4 F) (z : Connector M F U W Z) (nw : W ≠ N)
    (e : U ≠ W) (g : Hinders N v Z) :
    v ∈ W ∧ ∃ a ∈ U ∩ N, a ∈ W := by
  have no : ¬Touch Z N := fun k =>
    (z.only h.first.flip.left.1 k.symm).elim h.diff.symm nw.symm
  have z4 := sz _ z.member
  have vin := (g.major (sz _ (m.1 h.first.flip.left.1)) z4 h.crown.out no).1
  have sub := (g.retain h m sz z4 no h.first.left.1 h.diff z.left.2).2
  have keep : U ∩ N ⊆ Z := (inter_subset_inter Subset.rfl (subset_insert _ _)).trans sub
  have vw : v ∈ W := by
    obtain ⟨b,w,o⟩ := Sauer.Exchanges.Triples.outside m sz z.left.1 z.member z.outside z.left.2
    have eq := (o.mem.mp vin).resolve_right (fun k => h.far m sz k.2)
    have k := blocker (sz _ (m.1 z.left.1)) (sz _ (m.1 z.flip.left.1)) o
      (fun p => e (m.2.1 _ z.left.1 _ z.flip.left.1 p.symm)) z.flip.left.2
    exact eq.symm ▸ k.1
  refine ⟨vw,?_⟩
  obtain ⟨a,i,b,j,l⟩ := one_lt_card.mp (show 1 < (U ∩ N).card by rw [(h.enter m sz).2.2];decide)
  by_cases k : a ∈ W
  · exact ⟨a,i,k⟩
  exact ⟨b,j,z.flip.left.2.symm.keep (keep i) k (keep j) l.symm⟩

end Sauer.Anchors
