import AnclScatter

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
/-- Lock the marked variable at a row with one mark. At a released row,
the key is its variable. -/
structure Locks (M F : Family α) (V : Finset β) (Adj : β → β → Prop)
    (row : β → Finset α) (lock : Finset β) (key : Finset α → β) : Prop where
  outer : lock ⊆ Ordinary V Adj
  key_at : ∀ W ∈ M, (marks M F W).card = 1 → key W ∈ lock ∧ row (key W) = W
  unique : ∀ x ∈ lock, key (row x) = x

def barred (lock : Finset β) (row : β → Finset α) (release : Family α) :=
  lock.filter fun x => row x ∉ release

def gate (O : Fin 3 → Finset β) (lock : Finset β) (row : β → Finset α)
    (release : Family α) (c : Fin 3) : Finset β :=
  O c \ barred lock row release

theorem mem_gate : x ∈ gate O lock row release c ↔
    x ∈ O c ∧ (x ∈ lock → row x ∈ release) := by
  simp only [gate,mem_sdiff,barred,mem_filter]
  tauto

omit [DecidableEq β] in
theorem Locks.blocks (h : Locks M F V Adj row lock key)
    (t : ∀ W ∈ release, W ∈ M ∧ (marks M F W).card = 1) :
    (barred lock row release).card + release.card ≤ lock.card := by
  have enough : release ⊆ (lock.filter fun x => row x ∈ release).image row := by
    intro W k
    obtain ⟨i,r⟩ := h.key_at _ (t _ k).1 (t _ k).2
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨i,r.symm ▸ k⟩,r⟩
  have eq := card_filter_add_card_filter_not (s := lock) (fun x => row x ∈ release)
  have := (card_le_card enough).trans card_image_le
  unfold barred
  omega

theorem Locks.lost (h : Locks M F V Adj row lock key) (p : ∀ x ∈ Ordinary V Adj, ∀ c, x ∈ O c ↔ f x = c)
    (release : Family α) :
    (∑ c, (gate O lock row release c).card) + (barred lock row release).card = ∑ c, (O c).card := by
  let B := barred lock row release
  have eq (c) : (gate O lock row release c).card +
      (B.filter fun x => f x = c).card = (O c).card := by
    have e : O c ∩ B = B.filter fun x => f x = c := by
      ext x
      simp only [mem_inter,mem_filter]
      by_cases i : x ∈ B
      · exact ⟨fun a => ⟨i,(p _ (h.outer (mem_filter.mp i).1) _).mp a.1⟩,
          fun a => ⟨(p _ (h.outer (mem_filter.mp i).1) _).mpr a.2,i⟩⟩
      tauto
    rw [← e]
    exact card_sdiff_add_card_inter (O c) B
  have r := sum_congr (rfl : (univ : Finset (Fin 3)) = univ) (fun c _ => eq c)
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr
    (fun _ _ => mem_univ _)] at r
  exact r

end Sauer.Anchors
