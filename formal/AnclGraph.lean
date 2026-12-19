import Base
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
variable {β : Type*}
variable {V W X Y Z Q L R : Finset β} {Adj : β → β → Prop} {x y z a b : β}
variable {f g : β → Fin 3}

/-- Local neighbour set. No restriction is imposed off V. -/
def neighbors (V : Finset β) (Adj : β → β → Prop) (x : β) : Finset β := by
  classical
  exact V.filter (Adj x)

theorem mem_neighbors : y ∈ neighbors V Adj x ↔ y ∈ V ∧ Adj x y := by
  classical
  exact mem_filter

structure Subcubic (V : Finset β) (Adj : β → β → Prop) : Prop where
  symm : ∀ x ∈ V, ∀ y ∈ V, Adj x y → Adj y x
  irrefl : ∀ x ∈ V, ¬Adj x x
  bound : ∀ x ∈ V, (neighbors V Adj x).card ≤ 3

def Clique (V : Finset β) (Adj : β → β → Prop) (Q : Finset β) : Prop :=
  Q ⊆ V ∧ Q.card = 4 ∧ ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Adj x y

def Ordinary (V : Finset β) (Adj : β → β → Prop) : Finset β := by
  classical
  exact V.filter fun x => ∀ Q, Clique V Adj Q → x ∉ Q

theorem mem_ordinary :
    x ∈ Ordinary V Adj ↔ x ∈ V ∧ ∀ Q, Clique V Adj Q → x ∉ Q := by
  classical
  exact mem_filter

def Proper (V : Finset β) (Adj : β → β → Prop) (f : β → Fin 3) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, Adj x y → f x ≠ f y

def Colourable (V : Finset β) (Adj : β → β → Prop) : Prop :=
  ∃ f, Proper V Adj f

theorem neighbors_mono (i : W ⊆ V) : neighbors W Adj x ⊆ neighbors V Adj x := by
  intro y h
  exact mem_neighbors.mpr ⟨i (mem_neighbors.mp h).1,(mem_neighbors.mp h).2⟩

theorem Subcubic.sub (h : Subcubic V Adj) (i : W ⊆ V) : Subcubic W Adj :=
  ⟨fun _ a _ b => h.symm _ (i a) _ (i b),fun _ a => h.irrefl _ (i a),
    fun _ a => (card_le_card (neighbors_mono i)).trans (h.bound _ (i a))⟩

theorem Proper.sub (h : Proper V Adj f) (i : W ⊆ V) : Proper W Adj f :=
  fun _ a _ b => h _ (i a) _ (i b)

theorem Clique.sub (h : Clique W Adj Q) (i : W ⊆ V) : Clique V Adj Q :=
  ⟨h.1.trans i,h.2⟩

end Sauer.Anchors
