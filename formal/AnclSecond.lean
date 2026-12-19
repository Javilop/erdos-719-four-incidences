import AnclSlopeOne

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

/-- If the support were itself the other end of the new bridge,
two clear connectors and its unique private replacement would
replace two packed rows. -/
theorem Offer.same_row (p : Offer M F U N C P) (m : MaximalSize F M)
    (z : Connector M F U N Z) (c : ¬Touch C Z) (k : ¬Touch Z P) : False := by
  have a : Sauer.Products.Apart {Z} {C,P} := by
    have d : ¬Touch Z C := fun l => c l.symm
    simpa [Sauer.Products.Apart] using And.intro d k
  have h := (z.push.sum p.push a).bound m
  rw [union_idempotent] at h
  have t : ({U,N} : Family α).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  omega

theorem Source.exterior (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (o : Offer M F U W Z H)
    (c : ∀ i ∈ I, ¬Touch (bar B e i) Z)
    (only : ∀ i ∈ I, ∀ T, Private M F (bar B i (tail i)) T → T = wing i)
    (l : i ∈ I) : W ≠ bar B i (tail i) := by
  intro t
  have h : H = wing i := only _ l _ (t ▸ o.privateAt)
  exact (q.offer _ l).same_row m (t ▸ o.bridge) (c _ l) (h ▸ o.clear)

/-- Every distinct external bridge avoiding the common face
misses all three lateral private replacements. -/
theorem Slope.bridge (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M)
    (sz : Uniform 4 F) (z : Connector M F U W Z) (u : i ∈ I)
    (ne : W ≠ bar B i (tail i)) (off : ¬insert x B ⊆ Z) :
    ¬Touch (wing i) Z := by
  intro l
  have clear : ¬Touch Z (bar B i (tail i)) := fun r =>
    (z.only (q.row u) r.symm).elim (q.wing_free u) ne.symm
  obtain ⟨a,b,_⟩ := q.parts m sz u (sz _ z.member) l.symm off clear
  exact q.no_tail _ u (z.left.2.symm.unique a q.out b (q.outer _ u))

theorem Slope.second (q : Slope M F U B I e d tail wing x) (m : MaximalSize F M)
    (sz : Uniform 4 F) (o : Offer M F U W Z H) (n : U ≠ W)
    (c : ∀ i ∈ I, ¬Touch (bar B e i) Z)
    (only : ∀ i ∈ I, ∀ T, Private M F (bar B i (tail i)) T → T = wing i) :
    insert x B ⊆ Z ∨ insert x B ⊆ H := by
  by_cases k : insert x B ⊆ Z
  · exact .inl k
  have ext (i) (l : i ∈ I) := q.exterior m o c only l
  refine .inr (q.forced m sz (sz _ o.privateAt.mem)
    (fun g => n (o.privateAt.only _ q.member g.symm))
    (fun i l g => ext _ l (o.privateAt.only _ (q.row l) g.symm).symm) ?_)
  intro i l
  exact (q.offer _ l).blocks o m (c _ l) (q.bridge m sz o.bridge l (ext _ l) k)

end Sauer.Anchors
