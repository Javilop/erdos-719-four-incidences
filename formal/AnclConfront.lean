import AnclHitsFace
import AnclWheelEnd
import AnclSlopeEnd

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {G O W R K Y Z L : Finset α} {a b c d e f g s t u v w : α}
variable {I : Finset α} {i j k l x y z : α} {tail : α → α} {wing : α → Finset α}
variable {p b' t' : α}
variable {step pigment : α → α}
open Sauer.Products

variable {B' I' : Finset α} {e' d' x' : α} {tail' step' pigment' : α → α}
variable {wing' : α → Finset α}
/-- Three distinct positions cannot all be covered by two
conditions each holding at most once. -/
theorem avoid_two (t : I.card = 3) (f g : α → Prop)
    (u : ∀ i ∈ I, ∀ j ∈ I, f i → f j → i = j)
    (v : ∀ i ∈ I, ∀ j ∈ I, g i → g j → i = j) :
    ∃ i ∈ I, ¬f i ∧ ¬g i := by
  classical
  by_contra! h
  have a : (I.filter f).card ≤ 1 := card_le_one.mpr (by
    intro i r j s
    obtain ⟨x,y⟩ := mem_filter.mp r
    obtain ⟨w,z⟩ := mem_filter.mp s
    exact u _ x _ w y z)
  have b : (I.filter g).card ≤ 1 := card_le_one.mpr (by
    intro i r j s
    obtain ⟨x,y⟩ := mem_filter.mp r
    obtain ⟨w,z⟩ := mem_filter.mp s
    exact v _ x _ w y z)
  have d : I ⊆ I.filter f ∪ I.filter g := by
    intro i r
    by_cases k : f i
    · exact mem_union_left _ (mem_filter.mpr ⟨r,k⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨r,h i r k⟩)
  have := (card_le_card d).trans (card_union_le _ _)
  omega

/-- A lateral source facing a different source. First avoid its
common face twice. The unique possible supporting row would then
exclude that face from every connector, leaving a second row. -/
theorem Slope.no_duels (q : Slope M F U B I e d tail wing x)
    (p : Source M F W B' I' e' d' tail' wing')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (one : ∀ i ∈ I', ∀ j ∈ I', insert x B ⊆ wing' i → insert x B ⊆ wing' j → i = j)
    (play : ∀ j ∈ I', Duel M F U B I e d tail wing W
      (bar B' j (tail' j)) (bar B' e' j) (wing' j)) : False := by
  obtain ⟨j,w⟩ := card_pos.mp (show 0 < I'.card by rw [p.three];decide)
  have o := q.omit_base m sz p.member (play j w).farW
  obtain ⟨i,u,l,r⟩ := avoid_two p.three
    (fun i => insert x B ⊆ bar B' e' i) (fun i => insert x B ⊆ wing' i)
    (fun _ _ _ _ => p.single_bridge o) one
  obtain ⟨g,b⟩ := (play _ u).slope_bound q m sz l r
  obtain ⟨k,v,f,h⟩ := avoid_two p.three
    (fun k => k = i) (fun k => insert x B ⊆ wing' k)
    (fun _ _ _ _ y z => y.trans z.symm) one
  have c := single_join q.triple b.le (p.offer _ v).bridge.left.2
  exact f (p.index_inj v u (((play _ v).slope_bound q m sz c h).1.trans g.symm))

/-- All supporting rows at the opposite end of the bridge would
need two of three exterior indices, whereas at most one index
can be shared. -/
theorem Wheel.no_duels (q : Wheel M F U B I e d tail wing step pigment)
    (p : Source M F W B' I' e' d' tail' wing')
    (m : MaximalSize F M) (sz : Uniform 4 F)
    (z : Connector M F U W Z) (c : ∀ i ∈ I, ¬Touch (bar B e i) Z)
    (play : ∀ j ∈ I', Duel M F U B I e d tail wing W
      (bar B' j (tail' j)) (bar B' e' j) (wing' j)) : False :=
  p.limit m sz q.three (q.one_index m sz z c) (fun _ v => (play _ v).wheel_bound q m sz)

end Sauer.Anchors
