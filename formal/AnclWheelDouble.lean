import AnclWheelMixed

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

/-- Two cyclic contacts force two successive indices. If the third
is missing then the base point and the first tail are also forced. -/
theorem Duel.wheel_double (p : Duel M F U B I e d tail wing W R Y H)
    (q : Wheel M F U B I e d tail wing step pigment) (m : MaximalSize F M)
    (sz : Uniform 4 F) (u : i ∈ I) (v : j ∈ I) (w : k ∈ I) (n : i ≠ j)
    (r : i ≠ k) (s : j ≠ k) (ij : step i = j) (jk : step j = k) (ki : step k = i)
    (a : Touch H (wing i)) (b : Touch H (wing j)) (t : Touch Y (wing k)) :
    2 ≤ (R ∩ I).card := by
  have h4 := sz _ p.right.privateAt.mem
  obtain ⟨jx,tr⟩ := q.force u h4 a (p.external u).2.1
  obtain ⟨kx,_⟩ := q.force v h4 b (p.external v).2.1
  rw [ij] at jx
  rw [jk] at kx
  by_cases z : i ∈ H
  · have eq : I = {i,j,k} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset u (insert_subset v (singleton_subset_iff.mpr w)))
      rw [p.three,card_insert_of_notMem (by simp [n,r]),card_insert_of_notMem (by simp [s]),
        card_singleton]
    exact p.all_root (eq.symm ▸ (insert_subset z (insert_subset jx (singleton_subset_iff.mpr kx)) :
      ({i,j,k} : Finset α) ⊆ H))
  have tx := tr.resolve_left z
  have c := q.colour _ u
  have hx : pigment i ∈ H := a.symm.keep (by rw [q.form _ u];simp) z
    (by rw [q.form _ u];simp) (fun l => (p.foreign u).1 (l ▸ c))
  have eq := four_eq h4 hx jx kx tx
    (fun l => (p.foreign v).1 (l ▸ c)) (fun l => (p.foreign w).1 (l ▸ c))
    (fun l => (p.foreign u).2.1 (l ▸ c)) s
    (p.cross u v n).2.1.symm (p.cross u w r).2.1.symm
  have ep := p.root_tip.1
  have f := p.first
  have kt := (p.foreign w).2.1
  have tk := p.side _ w
  have ii := p.index _ v
  have jj := p.index _ w
  have ee := p.outer _ u
  have ti := (p.cross u w r).2.2
  have no : tail k ∉ H := by
    rw [eq]
    simp only [mem_insert,mem_singleton]
    grind
  have out : e ∉ H := by
    rw [eq]
    simp only [mem_insert,mem_singleton]
    grind
  apply False.elim
  refine p.deny q m sz w t (by rwa [ki]) no c ?_ (.inr out)
  rw [eq,ki]
  intro y l
  simp only [mem_insert,mem_singleton] at l ⊢
  grind

end Sauer.Anchors
