import AnclRegister

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products Sauer.FourUse
open scoped Classical
variable {α : Type*} [DecidableEq α]
variable {M F X Y K L C : Family α} {U T N D P H A B W S : Finset α}
variable {d e a b y z : α} {p q : Slot α} {s : Panel α} {c c' : Fin 3}
variable {V Q J : Finset (Slot α)} {Adj : Slot α → Slot α → Prop}
variable {links : Finset (Slot α) → Family α}
variable {allowed : Finset (Slot α) → Finset α → Slot α → Slot α → Prop}
variable {O : Fin 3 → Finset (Slot α)} {guardRows : Family α} {buy : Fin 3 → Family α}
variable {f : Finset α → Fin 3 → Finset α} {u : Finset α → Fin 3 → Family α}
theorem veto.owner (g : Selects M F s) (i : T ∈ banned M F s O buy U c)
    (e : (s T).2.2 = {d}) : d ∈ marks M F U ∧ T ∈ entries F M U d := by
  obtain ⟨_,_,a,h,e',u⟩ := g.recipient (mem_banned.mp i).1
  obtain rfl := singleton_inj.mp (e.symm.trans e')
  exact ⟨h,u⟩

theorem Register.three (r : Register M F s O buy) (g : Selects M F s)
    (m : MaximalSize F M) (sz : Uniform 4 F) (bound : Bounded F M) (w : U ∈ M)
    (three : (marks M F U).card = 3) : 2 ≤ (ready (marks M F U) (veto M F s O buy U)).card := by
  apply ready_three three
  intro d v c c' h t
  obtain ⟨T,i,e⟩ := h
  obtain ⟨P,k,a⟩ := t
  have n : 2 ≤ (marks M F U).card := by omega
  have z := record_unique m sz bound w v n (veto.owner g i e).2 (veto.owner g k a).2
  subst P
  exact r.low _ w three _ (mem_banned.mp i).1 _ _ (mem_banned.mp i).2.1 (mem_banned.mp k).2.1

theorem Register.four (r : Register M F s O buy) (w : U ∈ M)
    (four : (marks M F U).card = 4) : ready (marks M F U) (veto M F s O buy U) = univ := by
  apply ready_four four
  intro c
  let A := refused (marks M F U) (veto M F s O buy U) c
  have le : A.image (fun d => ({d} : Finset α)) ⊆
      (banned M F s O buy U c).image (fun T => (s T).2.2) := by
    intro W k
    obtain ⟨d,v,rfl⟩ := mem_image.mp k
    obtain ⟨T,i,e⟩ := (mem_refused.mp v).2
    exact mem_image.mpr ⟨_,i,e⟩
  have n := card_le_card le
  rw [card_image_of_injOn (fun _ _ _ _ eq => singleton_inj.mp eq)] at n
  exact n.trans (card_image_le.trans (r.high U w four c))

/-- The selected marks, at every row and for all three colors. -/
structure MarkedDrop (M F : Family α) (s : Panel α) (O : Fin 3 → Finset (Slot α))
    (buy : Fin 3 → Family α) (f : Finset α → Fin 3 → Finset α) : Prop where
  subset : ∀ U c, f U c ⊆ marks M F U
  small : ∀ U c, (f U c).card ≤ 2
  modest : ∀ U c, (marks M F U).card ≤ 2 →
    f U c = if keySlot M F U ∈ O c then marks M F U else ∅
  pair : ∀ U c, 3 ≤ (marks M F U).card →
    (f U c).card = if c ∈ ready (marks M F U) (veto M F s O buy U) then 2 else 0
  clear : ∀ U c, 3 ≤ (marks M F U).card → ∀ d ∈ f U c, ¬veto M F s O buy U d c

end Sauer.Anchors
