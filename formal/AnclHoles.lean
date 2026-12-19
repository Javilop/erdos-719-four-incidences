import AnclDrop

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
theorem in_free : d ∈ freeDrop M F O U c ↔ d ∈ U ∧ d ∉ marks M F U ∧ tag M F U d ∈ O c := by
  simp only [freeDrop,mem_filter,mem_sdiff,and_assoc]

theorem MarkedDrop.disjoint (j : MarkedDrop M F s O buy f) (U) (c) :
    Disjoint (freeDrop M F O U c) (f U c) :=
  disjoint_left.mpr fun _ l q => (in_free.mp l).2.1 (j.subset _ _ q)

theorem MarkedDrop.holes_sub (j : MarkedDrop M F s O buy f) : holes M F O f U c ⊆ U :=
  union_subset (fun _ i => (in_free.mp i).1) ((j.subset _ _).trans mark_sub)

theorem MarkedDrop.count (j : MarkedDrop M F s O buy f) (U) (c) :
    (holes M F O f U c).card = (freeDrop M F O U c).card + (f U c).card :=
  card_union_of_disjoint (j.disjoint U c)

theorem MarkedDrop.at_mark (_j : MarkedDrop M F s O buy f) (h : d ∈ marks M F U) :
    d ∈ holes M F O f U c ↔ d ∈ f U c := by
  exact ⟨fun i => (mem_union.mp i).resolve_left (fun g => (in_free.mp g).2.1 h),
    mem_union_right _⟩

theorem MarkedDrop.address (j : MarkedDrop M F s O buy f) (l : Flexible F M U d) (i : d ∈ holes M F O f U c) :
    tag M F U d ∈ O c := by
  rcases mem_union.mp i with h|h
  · exact (in_free.mp h).2.2
  have v := j.subset _ _ h
  have t := l.resolve_left (not_not.mpr v)
  rw [j.modest _ _ t] at h
  rw [tag_marked v]
  split at h
  · exact ‹keySlot M F U ∈ O c›
  exact (notMem_empty _ h).elim

theorem MarkedDrop.all_slots (j : MarkedDrop M F s O buy f) (l : holes M F O f U c = U)
    (i : p ∈ slots M F) (e : atRow p = U) : p ∈ O c := by
  obtain ⟨T,_,d,r,v,rfl⟩ := Sauer.FourUse.live.mp i
  change T = U at e
  subst T
  exact j.address v (l.symm ▸ r)

theorem MarkedDrop.cannot_overflow (j : MarkedDrop M F s O buy f) (l : holes M F O f U c = U) :
    (marks M F U).card ≤ 2 := by
  have sub : marks M F U ⊆ f U c :=
    fun d a => (j.at_mark a).mp (l.symm ▸ mark_sub a)
  exact (card_le_card sub).trans (j.small U c)

end Sauer.Anchors
