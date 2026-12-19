import AnclWheelDeny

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

theorem Wheel.turn (q : Wheel M F U B I e d tail wing step pigment)
    (u : i ∈ I) (v : j ∈ I) (w : k ∈ I)
    (n : i ≠ j) (r : i ≠ k) (s : j ≠ k) :
    (step i = j ∧ step j = k ∧ step k = i) ∨
    (step i = k ∧ step k = j ∧ step j = i) := by
  have eq : I = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset u (insert_subset v (singleton_subset_iff.mpr w)))
    rw [q.three,card_insert_of_notMem (by simp [n,r]),card_insert_of_notMem (by simp [s]),
      card_singleton]
  have f := q.next _ u
  have g := q.next _ v
  have h := q.next _ w
  rw [eq] at f g h
  have a := q.change _ u
  have b := q.change _ v
  have c := q.change _ w
  have m : step i ≠ step j := fun z => n (q.injective u v z)
  have l : step i ≠ step k := fun z => r (q.injective u w z)
  have p : step j ≠ step k := fun z => s (q.injective v w z)
  simp only [mem_insert,mem_singleton] at f g h
  grind

theorem Duel.two_root (p : Duel M F U B I e d tail wing W R Y H)
    (m : MaximalSize F M) (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I) (n : i ≠ j)
    (a : Touch H (bar B e i)) (b : Touch H (bar B e j)) :
    2 ≤ (R ∩ I).card := by
  obtain ⟨c,k,eq,_,no⟩ := p.tip m sz u v n a b
  have ch : c ∈ H := by rw [eq];simp
  have ri : i ∈ R := p.right.privateAt.hit.symm.keep ch no (by rw [eq];simp)
    (fun z => (p.foreign u).1 (z.symm ▸ k))
  have rj : j ∈ R := p.right.privateAt.hit.symm.keep ch no (by rw [eq];simp)
    (fun z => (p.foreign v).1 (z.symm ▸ k))
  exact one_lt_card.mpr ⟨i,mem_inter.mpr ⟨ri,u⟩,j,mem_inter.mpr ⟨rj,v⟩,n⟩

theorem Duel.all_root (p : Duel M F U B I e d tail wing W R Y H)
    (t : I ⊆ H) : 2 ≤ (R ∩ I).card := by
  have sub : I \ R ⊆ H \ R := fun _ h =>
    mem_sdiff.mpr ⟨t (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have n := (card_le_card sub).trans p.right.privateAt.hit.2
  have r := card_sdiff_add_card_inter I R
  rw [inter_comm,p.three] at r
  omega

end Sauer.Anchors
