import AnclSchedule
import MulLists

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
/-- The extra variable at a singly marked row. -/
def keySlot (M F : Family α) (U : Finset α) : Slot α := (U,marks M F U)

def oneRows (M F : Family α) := M.filter fun U => (marks M F U).card = 1

def locks (M F : Family α) := (oneRows M F).image (keySlot M F)

def rowVars (V : Finset (Slot α)) (U : Finset α) := V.filter fun p => atRow p = U

theorem mem_oneRows : U ∈ oneRows M F ↔ U ∈ M ∧ (marks M F U).card = 1 := mem_filter

theorem mem_locks : p ∈ locks M F ↔ atRow p ∈ oneRows M F ∧ p = keySlot M F (atRow p) := by
  constructor
  · intro l
    obtain ⟨U,w,rfl⟩ := mem_image.mp l
    exact ⟨w,rfl⟩
  rintro ⟨w,e⟩
  exact mem_image.mpr ⟨_,w,e.symm⟩

theorem locked (w : U ∈ M) (one : (marks M F U).card = 1) :
    keySlot M F U ∈ locks M F :=
  mem_image_of_mem _ (mem_oneRows.mpr ⟨w,one⟩)

theorem lock_live (l : p ∈ locks M F) : p ∈ slots M F := by
  obtain ⟨U,h,rfl⟩ := mem_image.mp l
  obtain ⟨w,one⟩ := mem_oneRows.mp h
  obtain ⟨d,i⟩ := card_pos.mp (show 0 < (marks M F U).card by omega)
  have f : Flexible F M U d := .inr (by omega)
  have r := tag_live w (mark_sub i) f
  rw [tag_marked i] at r
  exact r

theorem outside_locks (h : ∀ Q, Clique (slots M F) Adj Q → LiveEntry M F atRow faceOf Q (links Q)) (i : p ∈ locks M F) : p ∈ Ordinary (slots M F) Adj := by
  refine mem_ordinary.mpr ⟨lock_live i,?_⟩
  intro Q q j
  obtain ⟨d,u,n,g⟩ := (h _ q).positions.fresh _ j
  have v : d ∈ faceOf p := by
    refine mem_sdiff.mpr ⟨u,?_⟩
    have e : p.2 = marks M F (atRow p) := congrArg Prod.snd (mem_locks.mp i).2
    exact e.symm ▸ n
  exact notMem_erase _ _ (g ▸ v)

theorem locks_valid (h : ∀ Q, Clique (slots M F) Adj Q → LiveEntry M F atRow faceOf Q (links Q)) :
    Locks M F (slots M F) Adj atRow (locks M F) (keySlot M F) :=
  ⟨fun _ i => outside_locks h i,fun _ w e => ⟨locked w e,rfl⟩,
    fun _ i => (mem_locks.mp i).2.symm⟩

end Sauer.Anchors
