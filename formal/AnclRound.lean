import AnclOwner

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Anchors
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α β : Type*} [DecidableEq α]
variable {M F : Family α} {U T N D P H A B C : Finset α}
variable {row face : β → Finset α} {V Q : Finset β} {x y : β}
variable {z w : β} {a b d e s t : α} {i j : β → α}

variable {f r : α} {G : Finset α} {X X' : Family α}
open Sauer.Products
variable {S : Finset α}
variable {ι : Type*} {L K T₀ : Finset ι} {slots : ι → Finset β} {links : ι → Family α}
variable {chosen : ι → β} {common target : ι → Finset α} {u v t₀ r₀ : ι}
variable {S₁ : Finset α}
variable {x₀ y₀ : ι → β} {origin : ι → ι}
variable {job : ι → Job} {keep : ι → β}
variable {kind : Job} {r' : ι → Finset α}
variable {U' : Finset α}
open scoped Classical
variable {demand : Finset α → Fin 3} {C₀ P₀ H₀ : Finset ι}
variable {W : Finset α} {O : Fin 3 → Finset β} {R₀ : Family α}
variable {buy : Fin 3 → Family α} {direct : Prop} {count : ℕ} {c c' : Fin 3}
/-- Local promises made for every live component. Only marked
positions may repeat. A double omission must occur in an ordinary
component and the corresponding connector is paid for. -/
structure Round (M F : Family α) (Q : Finset β) (row face : β → Finset α)
    (demand : Finset α → Fin 3) (buy : Fin 3 → Family α) (R₀ : Family α)
    (direct : Prop) (count : ℕ) (O : Fin 3 → Finset β) : Prop where
  inside : ∀ c, O c ⊆ Q
  total : (∑ c, (O c).card) = count
  once : ∀ c c' x, x ∈ O c → x ∈ O c' → c = c' ∨ (marks M F (row x)).Nonempty
  double : ∀ c, ∀ x ∈ O c, ∀ y ∈ O c, x ≠ y →
    direct ∧ ∃ A ∈ buy c, A ⊆ face x ∪ face y
  safe : ∀ W ∈ R₀, ∃ x ∈ Q, row x = W ∧ x ∉ O (demand W)

theorem one_each (q : 3 ≤ Q.card) :
    ∃ f : Fin 3 → β, Function.Injective f ∧ ∀ c, f c ∈ Q := by
  let deny := fun _ : β => (none : Option (Fin 3))
  obtain ⟨f,k,t⟩ := lateral Q q deny
  have g : ∀ c, c ∈ payable Q deny := by
    intro c
    obtain ⟨x,u⟩ := card_pos.mp (show 0 < Q.card by omega)
    exact mem_payable.mpr ⟨x,u,by simp [deny]⟩
  exact ⟨f,fun _ _ h => k (g _) (g _) h,fun c => (t _ (g c)).1⟩

theorem single_round (h : Q.card = 4) (l : w ∈ Q) :
    ∃ O, Round M F Q row face demand buy ∅ direct 3 O ∧ ∀ c, w ∉ O c := by
  classical
  obtain ⟨f,k,t⟩ := one_each (Q := Q.erase w) (by rw [card_erase_of_mem l,h])
  refine ⟨fun c => {f c},⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro c
    exact singleton_subset_iff.mpr (mem_of_mem_erase (t c))
  · simp
  · intro c d x i j
    exact .inl (k ((mem_singleton.mp i).symm.trans (mem_singleton.mp j)))
  · intro c x i y j n
    exact (n ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)).elim
  · simp
  intro c i
  exact (mem_erase.mp (t c)).1 (mem_singleton.mp i).symm

theorem repeat_round (a : x ∈ Q) (b : y ∈ Q) (n : x ≠ y)
    (h : (marks M F (row y)).Nonempty) :
    Round M F Q row face demand buy {row x} direct 3 (fun _ => {y}) := by
  refine ⟨fun _ => singleton_subset_iff.mpr b,by simp,?_,?_,?_⟩
  · intro _ _ z i _
    exact .inr ((mem_singleton.mp i).symm ▸ h)
  · intro _ u i v j g
    exact (g ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)).elim
  intro W t
  rw [mem_singleton.mp t]
  exact ⟨x,a,rfl,fun i => n (mem_singleton.mp i)⟩

end Sauer.Anchors
