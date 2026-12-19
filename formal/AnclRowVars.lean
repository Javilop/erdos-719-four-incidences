import AnclWire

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
theorem row_mem : p ∈ rowVars V U ↔ p ∈ V ∧ atRow p = U := mem_filter

theorem local_eq : rowVars (slots M F) U = localVars M F U ∩ slots M F := by
  ext p
  constructor
  · intro l
    obtain ⟨i,rfl⟩ := row_mem.mp l
    obtain ⟨U,w,d,q,f,rfl⟩ := Sauer.FourUse.live.mp i
    exact mem_inter.mpr ⟨mem_localVars.mpr ⟨d,q,f,rfl⟩,tag_live w q f⟩
  intro l
  obtain ⟨a,b⟩ := mem_inter.mp l
  obtain ⟨d,_,_,rfl⟩ := mem_localVars.mp a
  exact row_mem.mpr ⟨b,rfl⟩

theorem row_valid (w : U ∈ M) : rowVars (slots M F) U = localVars M F U := by
  rw [local_eq,inter_eq_left.mpr]
  exact fun _ i => mem_biUnion.mpr ⟨U,w,i⟩

theorem row_total (k : V ⊆ slots M F) : ∑ U ∈ M, (rowVars V U).card = V.card := by
  unfold rowVars
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr]
  exact fun _ i => row_live (k i)

theorem lock_count : (locks M F).card = (oneRows M F).card := by
  apply card_image_of_injOn
  intro U _ T _ g
  exact congrArg Prod.fst g

theorem row_free (w : U ∈ M) (g : marks M F U = ∅) :
    (rowVars (slots M F) U).card = U.card := by
  have t : localVars M F U = U.image (fun d => (U,({d} : Finset α))) := by
    ext p
    simp only [mem_localVars,mem_image,Flexible,g,notMem_empty,not_false_eq_true,
      true_or,true_and,tag,if_false]
  rw [row_valid w,t,card_image_of_injOn]
  intro d _ e _ h
  exact singleton_inj.mp (congrArg Prod.snd h)

theorem row_le (i : V ⊆ slots M F) (U) :
    (rowVars V U).card ≤ ((U \ marks M F U).filter fun d => tag M F U d ∈ V).card +
      if keySlot M F U ∈ V then 1 else 0 := by
  let L := ((U \ marks M F U).filter fun d => tag M F U d ∈ V).image (tag M F U)
  let A : Finset (Slot α) := if keySlot M F U ∈ V then {keySlot M F U} else ∅
  have sub : rowVars V U ⊆ L ∪ A := by
    intro p h
    obtain ⟨a,rfl⟩ := row_mem.mp h
    obtain ⟨T,_,d,u,_,rfl⟩ := Sauer.FourUse.live.mp (i a)
    by_cases g : d ∈ marks M F T
    · have eq : tag M F T d = keySlot M F T := tag_marked g
      have j : keySlot M F T ∈ V := eq ▸ a
      apply mem_union_right
      change tag M F T d ∈ if keySlot M F T ∈ V then {keySlot M F T} else ∅
      rw [if_pos j]
      exact mem_singleton.mpr eq
    exact mem_union_left _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,g⟩,a⟩,rfl⟩)
  have size : A.card = if keySlot M F U ∈ V then 1 else 0 := by
    unfold A
    split <;> simp
  exact (card_le_card sub).trans ((card_union_le L A).trans (Nat.add_le_add card_image_le size.le))

end Sauer.Anchors
