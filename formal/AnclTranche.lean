import AnclContact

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
theorem tranche_sub (w : U ∈ M) : u U c ⊆ tranche M buy u c :=
  fun _ i => mem_union_right _ (mem_biUnion.mpr ⟨_,w,i⟩)

theorem tranche_both (w : U ∈ M) : buy c ∪ u U c ⊆ tranche M buy u c :=
  union_subset subset_union_left (tranche_sub w)

theorem MarkedDrop.contact (j : MarkedDrop M F s O buy f)
    (r : Register M F s O buy) (g : Selects M F s) (z : ∀ U ∈ M, ∀ c, Receipt M F O buy f U c (u U c))
    (i : T ∈ overlap F M) (c) : Pays (tranche M buy u c) T := by
  by_contra v
  have n : ¬Pays (buy c) T := fun a => v (a.mono subset_union_left)
  have both (p) (k : Supplied M F T p) : p ∈ O c := by
    have d := row_live k.1
    exact j.flex k (z _ d _) (fun a => v (a.mono (tranche_sub d)))
  have l := both _ (g _ i).first
  by_cases a : (s T).2 ∈ slots M F
  · exact n (r.direct _ i _ l (both _ ((g _ i).second.living a)))
  have d := (g _ i).second.row
  exact v ((j.fixed g i a (z _ d _) l n).mono (tranche_sub d))

theorem MarkedDrop.covers (j : MarkedDrop M F s O buy f)
    (r : Register M F s O buy) (g : Selects M F s) (z : ∀ U ∈ M, ∀ c, Receipt M F O buy f U c (u U c))
    (c) : Covers F (tranche M buy u c) := by
  intro T i
  by_cases v : T ∈ M
  · exact (z _ v c).row.mono (tranche_sub v)
  by_cases b : ∃ U ∈ M, Private M F U T
  · obtain ⟨U,w,p⟩ := b
    exact ((z _ w c).priv _ p).mono (tranche_both w)
  exact j.contact r g z (mem_overlap.mpr ⟨i,v,fun _ w p => b ⟨_,w,p⟩⟩) c

theorem Strategy.tranche_triples (t : Strategy M F (slots M F) Adj atRow faceOf links allowed (locks M F) O buy guardRows) (z : ∀ U ∈ M, ∀ c, Receipt M F O buy f U c (u U c))
    (c) : Uniform 3 (tranche M buy u c) := by
  intro T i
  rcases mem_union.mp i with b|b
  · exact t.triples c _ b
  obtain ⟨U,w,h⟩ := mem_biUnion.mp b
  exact (z _ w c).triples _ h

end Sauer.Anchors
