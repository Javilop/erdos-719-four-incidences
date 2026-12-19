import MulFront

set_option autoImplicit false
open Finset Sauer.Exchanges Sauer.Exchanges.Triples
noncomputable section
namespace Sauer.FourUse
variable {α : Type*} [DecidableEq α] {F M : Family α} {k : ℕ}
variable {U V T P Q A : Finset α} {x y z d e : α}

/-- All members using one of the chosen row's faces. -/
def throughFace (F : Family α) (U : Finset α) (d : α) : Family α :=
  F.filter fun T => U.erase d ⊆ T

def quota (M F : Family α) (U : Finset α) : ℕ :=
  if (marks M F U).card ≤ 1 then 4 else 3

def Bounded (F M : Family α) : Prop :=
  ∀ U ∈ M, ∀ d ∈ U, (throughFace F U d).card ≤ quota M F U

/-- Only the nonprivate occurrences need to be recorded. -/
def entries (F M : Family α) (U : Finset α) (d : α) : Family α :=
  throughFace (overlap F M) U d

theorem onFace : T ∈ throughFace F U d ↔ T ∈ F ∧ U.erase d ⊆ T :=
  mem_filter

theorem entry : T ∈ entries F M U d ↔ T ∈ overlap F M ∧ U.erase d ⊆ T :=
  onFace

theorem extra (h : T ∈ entries F M U d) : T ∉ M :=
  (mem_overlap.mp (entry.mp h).1).2.1

theorem coord_subset (o : Owner U T d y) : U.erase d ⊆ T := by
  rw [o.eq]
  exact subset_insert _ _

theorem entry_owner (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (du : d ∈ U) (t : T ∈ entries F M U d) : ∃ y, Owner U T d y := by
  obtain ⟨ft,nt,_⟩ := mem_overlap.mp (entry.mp t).1
  have sub := (entry.mp t).2
  have eq := (sz _ (m.1 hu)).trans (sz _ ft).symm
  have pos := card_pos.mpr (show U.Nonempty from ⟨d,du⟩)
  have h : Touch U T := touching_face eq (by rw [card_erase_of_mem du]; omega)
    (erase_subset _ _) sub
  obtain ⟨e,y,o⟩ := outside m sz hu ft nt h
  have : e = d := by
    by_contra ne
    exact o.not_hole (sub (mem_erase.mpr ⟨ne,o.hole⟩))
  exact ⟨y,this ▸ o⟩

theorem charged (m : MaximalSize F M) (bound : Bounded F M) (hu : U ∈ M)
    (du : d ∈ U) :
    (entries F M U d).card + 1 ≤ quota M F U := by
  have sub : insert U (entries F M U d) ⊆ throughFace F U d := by
    intro T ht
    rcases mem_insert.mp ht with rfl | en
    · exact onFace.mpr ⟨m.1 hu,erase_subset _ _⟩
    exact onFace.mpr ⟨(mem_overlap.mp (entry.mp en).1).1,(entry.mp en).2⟩
  have n := (card_le_card sub).trans (bound U hu d du)
  rwa [card_insert_of_notMem (fun t => extra t hu)] at n

theorem marked_charge (m : MaximalSize F M) (sz : Uniform k F)
    (bound : Bounded F M) (hu : U ∈ M) (ma : d ∈ marks M F U) :
    (entries F M U d).card + 2 ≤ quota M F U := by
  obtain ⟨P,y,p,o⟩ := one_mark m sz hu ma
  have sub : insert P (insert U (entries F M U d)) ⊆ throughFace F U d := by
    intro T ht
    rcases mem_insert.mp ht with rfl | en
    · exact onFace.mpr ⟨p.mem,coord_subset o⟩
    rcases mem_insert.mp en with rfl | e
    · exact onFace.mpr ⟨m.1 hu,erase_subset _ _⟩
    exact onFace.mpr ⟨(mem_overlap.mp (entry.mp e).1).1,(entry.mp e).2⟩
  have np : P ∉ insert U (entries F M U d) := by
    intro h
    rcases mem_insert.mp h with e|en
    · exact p.out (e.symm ▸ hu)
    exact (mem_overlap.mp (entry.mp en).1).2.2 U hu p
  have n := (card_le_card sub).trans (bound U hu d (mark_sub ma))
  rw [card_insert_of_notMem np,card_insert_of_notMem (fun t => extra t hu)] at n
  exact n

theorem record_unique (m : MaximalSize F M) (sz : Uniform k F)
    (bound : Bounded F M) (hu : U ∈ M) (ma : d ∈ marks M F U)
    (high : 2 ≤ (marks M F U).card)
    (tp : P ∈ entries F M U d) (tq : Q ∈ entries F M U d) : P = Q := by
  have n := marked_charge m sz bound hu ma
  rw [quota,if_neg (by omega)] at n
  exact card_le_one.mp (show (entries F M U d).card ≤ 1 by omega) _ tp _ tq

end Sauer.FourUse
