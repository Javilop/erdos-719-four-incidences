import AnclMissing
import AnclWheelOne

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

/-- Local data at the far end of an ordinary bridge. Only the
supporting row R may be touched by its private member H. -/
structure Duel (M F : Family α) (U B I : Finset α) (e d : α)
    (tail : α → α) (wing : α → Finset α) (W R Y H : Finset α) : Prop
    extends Source M F U B I e d tail wing where
  right : Offer M F W R Y H
  main : W ≠ U
  other : R ≠ U
  pair : W ≠ R
  farW : ∀ i ∈ I, W ≠ bar B i (tail i)
  farR : ∀ i ∈ I, R ≠ bar B i (tail i)
  root_pair : (W ∩ U).card = 2
  free : ∀ i ∈ I, ¬Touch Y (bar B e i)
  inside : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬Touch Y (bar B i j)
  block : ∀ i ∈ I, Touch Y (wing i) ∨ Touch H (bar B e i) ∨ Touch H (wing i)

theorem Source.duel (q : Source M F U B I e d tail wing)
    (m : MaximalSize F M) (sz : Uniform 4 F) (z : Connector M F U W Z)
    (p : Offer M F W R Y H) (n : W ≠ U) (t : R ≠ U) (r : W ≠ R)
    (fw : ∀ i ∈ I, W ≠ bar B i (tail i))
    (fr : ∀ i ∈ I, R ≠ bar B i (tail i))
    (zc : ∀ i ∈ I, ¬Touch Z (bar B e i)) (zp : ∀ i ∈ I, ¬Touch Z (wing i))
    (zy : ¬Touch Z Y) (zh : ¬Touch Z H)
    (f : ∀ i ∈ I, ¬Touch Y (bar B e i))
    (l : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬Touch Y (bar B i j)) :
    Duel M F U B I e d tail wing W R Y H := by
  refine ⟨q,p,n,t,r,fw,fr,(common_two m sz z.flip n).1,f,l,?_⟩
  intro i u
  by_contra! h
  apply (q.offer _ u).chain p z m (zc _ u) (zp _ u) zy zh
  intro X a T b
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact fun g => f _ u g.symm
  · exact fun g => h.2.1 g.symm
  · exact fun g => h.1 g.symm
  exact fun g => h.2.2 g.symm

theorem Duel.external (p : Duel M F U B I e d tail wing W R Y H) (u : i ∈ I) :
    ¬Touch Y (bar B i (tail i)) ∧ ¬Touch H (bar B i (tail i)) ∧
    ¬Touch R (bar B e i) ∧ ¬Touch R (wing i) ∧ ¬Touch W (wing i) :=
  ⟨fun h => (p.right.bridge.only (p.row u) h.symm).elim (p.farW _ u).symm (p.farR _ u).symm,
    fun h => p.farR _ u (p.right.privateAt.only _ (p.row u) h.symm).symm,
    fun h => ((p.offer _ u).bridge.only p.right.bridge.flip.left.1 h).elim p.other (p.farR _ u),
    fun h => p.farR _ u ((p.offer _ u).privateAt.only _ p.right.bridge.flip.left.1 h),
    fun h => p.farW _ u ((p.offer _ u).privateAt.only _ p.right.bridge.left.1 h)⟩

theorem Duel.exterior (p : Duel M F U B I e d tail wing W R Y H) :
    ¬Touch Y U ∧ ¬Touch H U :=
  ⟨fun h => (p.right.bridge.only p.member h.symm).elim p.main.symm p.other.symm,
    fun h => p.other (p.right.privateAt.only _ p.member h.symm).symm⟩

theorem Duel.tip (p : Duel M F U B I e d tail wing W R Y H)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I) (n : i ≠ j)
    (a : Touch H (bar B e i)) (b : Touch H (bar B e j)) :
    ∃ c ∈ B, H = {c,e,i,j} ∧ c ∉ Y ∧ c ∉ R := by
  apply p.missing m sz u v n p.right a b p.exterior.2
    (fun _ k => (p.external k).2.1) (fun _ k => (p.external k).2.2.1)
  exact fun h => ((p.link _ u _ v n).only p.right.bridge.flip.left.1 h).elim
    (p.farR _ u) (p.farR _ v)

end Sauer.Anchors
