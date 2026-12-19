import AnclReceipt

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
theorem Receipt.unpaid (e : Receipt M F O buy f U c C)
    (i : d ∈ U) (t : T ∈ entries F M U d) (n : ¬Pays C T) :
    d ∈ holes M F O f U c := by
  by_contra v
  exact n ⟨_,e.retained (mem_image.mpr ⟨d,mem_sdiff.mpr ⟨i,v⟩,rfl⟩),(entry.mp t).2⟩

theorem MarkedDrop.flex (j : MarkedDrop M F s O buy f)
    (l : Supplied M F T p) (e : Receipt M F O buy f p.1 c C)
    (n : ¬Pays C T) : p ∈ O c := by
  obtain ⟨d,k,v⟩ := debit.mp l.2
  obtain ⟨a,b,t⟩ := tag_recovers l.1 k
  exact t ▸ j.address b (e.unpaid a v n)

theorem MarkedDrop.fixed (j : MarkedDrop M F s O buy f)
    (g : Selects M F s) (k : T ∈ overlap F M) (l : (s T).2 ∉ slots M F)
    (e : Receipt M F O buy f (s T).2.1 c C) (i : (s T).1 ∈ O c)
    (h : ¬Pays (buy c) T) : Pays C T := by
  have v := (g _ k).second.passive l
  obtain ⟨d,a,b,t⟩ := v.fixed
  by_contra n
  have o := e.unpaid (mark_sub a) t n
  have y := (j.at_mark a).mp o
  exact j.clear _ _ v.many _ y ⟨T,mem_banned.mpr ⟨on_list.mpr ⟨k,rfl,l⟩,i,h⟩,b⟩

def tranche (M : Family α) (buy : Fin 3 → Family α) (u : Finset α → Fin 3 → Family α)
    (c : Fin 3) : Family α := buy c ∪ M.biUnion (fun U => u U c)

end Sauer.Anchors
