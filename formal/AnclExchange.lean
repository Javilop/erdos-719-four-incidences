import AnclAssign
import Regions

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}

open Sauer.Products
variable {X Y X' Y' : Family α} {n t : ℕ} {W R J K Z : Finset α}

/-- A local packing of known size supported by a small list of rows. -/
structure Push (M F X Y : Family α) (n : ℕ) : Prop where
  inside : X ⊆ F
  packed : Packed X
  count : X.card = n
  contacts_in : ∀ T ∈ X, contacts M T ⊆ Y

theorem Push.bound (p : Push M F X Y n) (m : MaximalSize F M) : n ≤ Y.card :=
  p.count ▸ transfer m X Y p.inside p.packed p.contacts_in

theorem Push.sum (p : Push M F X Y n) (q : Push M F X' Y' t)
    (a : Apart X X') : Push M F (X ∪ X') (Y ∪ Y') (n+t) := by
  refine ⟨union_subset p.inside q.inside,a.packed p.packed q.packed,?_,?_⟩
  · rw [card_union_of_disjoint a.disjoint,p.count,q.count]
  intro T i
  exact (mem_union.mp i).elim (fun k => (p.contacts_in _ k).trans subset_union_left)
    (fun k => (q.contacts_in _ k).trans subset_union_right)

theorem push_one (i : T ∈ F) (s : contacts M T ⊆ Y) : Push M F {T} Y 1 := by
  refine ⟨singleton_subset_iff.mpr i,?_,card_singleton _,?_⟩
  · exact fun _ a _ b _ => (mem_singleton.mp a).trans (mem_singleton.mp b).symm
  intro X j
  rw [mem_singleton.mp j]
  exact s

theorem push_private (p : Private M F U P) : Push M F {P} {U} 1 :=
  push_one p.mem (fun _ i => mem_singleton.mpr
    (p.only _ (in_contact.mp i).1 (in_contact.mp i).2))

theorem Connector.push (c : Connector M F U N C) : Push M F {C} {U,N} 1 :=
  push_one c.member c.exactRows.subset

structure Offer (M F : Family α) (U N C P : Finset α) : Prop where
  bridge : Connector M F U N C
  privateAt : Private M F N P
  clear : ¬Touch C P

theorem Offer.push (p : Offer M F U N C P) : Push M F {C,P} {U,N} 2 := by
  have a : Apart {C} {P} := by simpa [Apart] using p.clear
  have t := p.bridge.push.sum (push_private p.privateAt) a
  rw [union_eq_left.mpr (show ({N} : Family α) ⊆ {U,N} by simp)] at t
  simpa only [singleton_union] using t

theorem Offer.clash (p : Offer M F U N C P) (q : Offer M F U W J H)
    (m : MaximalSize F M) : ¬ Apart {C,P} {J,H} := by
  intro a
  have h := (p.push.sum q.push a).bound m
  have t : ({U,N} : Family α) ∪ {U,W} = {U,N,W} := by
    ext x; simp
  have g : ({N,W} : Family α).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have := card_insert_le U ({N,W} : Family α)
  rw [t] at h
  omega

end Sauer.Anchors
