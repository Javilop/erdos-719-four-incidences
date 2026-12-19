import AnclExchange

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}

open Sauer.Products
variable {W R J K Z : Finset α}

theorem Offer.chain (p : Offer M F U N C P) (q : Offer M F W R J H)
    (link : Connector M F U W Z) (m : MaximalSize F M)
    (zc : ¬Touch Z C) (zp : ¬Touch Z P) (zj : ¬Touch Z J) (zh : ¬Touch Z H) :
    ¬ Apart {C,P} {J,H} := by
  intro a
  have t := p.push.sum q.push a
  have t' : Apart {Z} (({C,P} : Family α) ∪ {J,H}) := by
    intro V i Y j
    rw [mem_singleton.mp i]
    simp only [mem_union,mem_insert,mem_singleton] at j
    grind
  have h := (link.push.sum t t').bound m
  rw [union_eq_right.mpr (show ({U,W} : Family α) ⊆ {U,N} ∪ {W,R} from by
    intro x g; simp only [mem_union,mem_insert,mem_singleton] at *;grind)] at h
  have pair (x y : Finset α) : ({x,y} : Family α).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have := (card_union_le _ _).trans (Nat.add_le_add (pair U N) (pair W R))
  omega

theorem Connector.law (c : Connector M F U N C) (m : MaximalSize F M)
    (p : Private M F U P) (q : Private M F N H)
    (a : ¬Touch P C) (b : ¬Touch H C) : Touch P H := by
  by_contra d
  have u : Offer M F U N C H := ⟨c,q,fun l => b l.symm⟩
  have apart : Apart {P} {C,H} := by simpa [Apart] using And.intro a d
  have h := ((push_private p).sum u.push apart).bound m
  rw [union_eq_right.mpr (show ({U} : Family α) ⊆ {U,N} by simp)] at h
  have t : ({U,N} : Family α).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  omega

theorem Offer.blocks (p : Offer M F U N C P) (q : Offer M F U W J H)
    (m : MaximalSize F M) (d : ¬Touch C J) (e : ¬Touch P J) : Touch H C ∨ Touch H P := by
  by_contra! h
  apply p.clash q m
  intro X i Y j
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact d
  · exact fun g => h.1 g.symm
  · exact e
  exact fun g => h.2 g.symm

end Sauer.Anchors
