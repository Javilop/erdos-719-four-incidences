import AnclTask
import AnclLocks

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples Sauer.Products
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {M F X : Family α} {U T N D P H A B C W S : Finset α}
variable {row face : β → Finset α} {V Q Y lock : Finset β} {x y z : β} {Adj : β → β → Prop}
variable {links : Finset β → Family α} {allowed : Finset β → Finset α → β → β → Prop}
variable {demand : Finset α → Fin 3} {f : β → Fin 3} {key : Finset α → β}
variable {omitAt : Finset β → Fin 3 → Finset β} {O : Fin 3 → Finset β}
variable {release guardRows : Family α} {buy : Fin 3 → Family α} {c c' : Fin 3}
variable {D₀ : Fin 3 → Finset β} {H₀ : Finset β}
variable {skip : Finset β} {l₀ : Finset α}
/-- Three schedules on the entire graph, after suppressing locked variables
except those whose private replacement has been purchased. -/
structure Strategy (M F : Family α) (V : Finset β) (Adj : β → β → Prop)
    (row face : β → Finset α) (links : Finset β → Family α)
    (allowed : Finset β → Finset α → β → β → Prop) (lock : Finset β)
    (O : Fin 3 → Finset β) (buy : Fin 3 → Family α) (guardRows : Family α) : Prop where
  inside : ∀ c, O c ⊆ V
  edges : ∀ c, ∀ x ∈ O c, ∀ y ∈ O c, Adj x y →
    ∃ Q, Clique V Adj Q ∧ x ∈ Q ∧ y ∈ Q ∧
      Reimburse M F Q row face (links Q) (allowed Q) (buy c) x y
  triples : ∀ c, ∀ S ∈ buy c, S.card = 3
  repaid : ∀ c, ∀ x ∈ O c, x ∈ lock → Repaid M F (row x) (buy c) ∧
    ∃ y ∈ V, y ∉ lock ∧ row y = row x ∧ y ∉ O c
  secured : ∀ W ∈ guardRows, W ∈ M ∧ marks M F W = ∅ ∧ ∃ x ∈ V,
    row x = W ∧ ∀ c, x ∉ O c
  total : V.card + (∑ c, (buy c).card) ≤
    (∑ c, (O c).card) + lock.card + guardRows.card
  once : ∀ W ∈ M, marks M F W = ∅ → 4 ≤ (V.filter fun x => row x = W).card →
    ∀ c c', (∀ x ∈ V, row x = W → x ∈ O c ∧ x ∈ O c') → c = c'
  outside : ∀ x ∈ Ordinary V Adj, ∀ c c', x ∈ O c → x ∈ O c' → c = c'

theorem Task.schedule (t : Task M F V Adj row face links allowed (fun W => f (key W)) O buy release guardRows)
    (h : Locks M F V Adj row lock key) (p : ∀ x ∈ Ordinary V Adj, ∀ c, x ∈ O c ↔ f x = c) :
    Strategy M F V Adj row face links allowed lock (gate O lock row release) buy guardRows := by
  refine ⟨fun _ _ i => t.inside _ (mem_gate.mp i).1,?_,t.triples,?_,?_,?_,?_,?_⟩
  · intro c x i y k
    exact t.edges c x (mem_gate.mp i).1 y (mem_gate.mp k).1
  · intro c x i l
    obtain ⟨e,g⟩ := mem_gate.mp i
    obtain ⟨r,y,j,n,v,b⟩ := t.repaid _ (g l)
    have d := (p _ (h.outer l) _).mp e
    rw [h.unique _ l,d] at r b
    exact ⟨r,_,j,fun z => n (h.outer z),v,fun z => b (mem_gate.mp z).1⟩
  · intro W k
    obtain ⟨w,e,x,i,g,b⟩ := t.secured _ k
    exact ⟨w,e,x,i,g,fun _ z => b _ (mem_gate.mp z).1⟩
  · have a := t.total
    have d := h.lost p release
    have e := h.blocks (release := release) fun _ k =>
      ⟨(t.repaid _ k).1.1,(t.repaid _ k).1.2.1⟩
    omega
  · intro W w e k c d v
    exact t.once _ w e k _ _ (fun x i g =>
      ⟨(mem_gate.mp (v x i g).1).1,(mem_gate.mp (v x i g).2).1⟩)
  intro x i c d g k
  exact ((p _ i _).mp (mem_gate.mp g).1).symm.trans ((p _ i _).mp (mem_gate.mp k).1)

end Sauer.Anchors
